//! Almacenamiento persistente ACID del SMG usando `redb`.

use std::collections::BTreeMap;
use std::path::Path;

use blodus_hir::NodeId;
use redb::{Database, ReadableDatabase, ReadableTable, TableDefinition};

use crate::error::SmgError;
use crate::hash::NodeHash;

const NODES_TABLE: TableDefinition<&str, &[u8]> = TableDefinition::new("smg_nodes_v1");
const VERIFIED_TABLE: TableDefinition<&str, &[u8]> = TableDefinition::new("smg_verified_v1");

const RECORD_LEN: usize = 96; // full (32) + interface (32) + local (32)
const HASH_LEN: usize = 32;

/// Registro criptográfico almacenado por cada nodo en el SMG.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NodeRecord {
    pub full: NodeHash,
    pub interface: NodeHash,
    pub local: NodeHash,
}

impl NodeRecord {
    fn encode(&self) -> [u8; RECORD_LEN] {
        let mut buf = [0u8; RECORD_LEN];
        buf[0..32].copy_from_slice(self.full.as_bytes());
        buf[32..64].copy_from_slice(self.interface.as_bytes());
        buf[64..96].copy_from_slice(self.local.as_bytes());
        buf
    }

    fn decode(id: &str, bytes: &[u8]) -> Result<Self, SmgError> {
        if bytes.len() != RECORD_LEN {
            return Err(SmgError::CorruptRecord(format!(
                "Registro inválido para '{id}': se esperaban {RECORD_LEN} bytes, se obtuvieron {}",
                bytes.len()
            )));
        }
        let full = decode_hash(&bytes[0..32]);
        let interface = decode_hash(&bytes[32..64]);
        let local = decode_hash(&bytes[64..96]);
        Ok(Self {
            full,
            interface,
            local,
        })
    }
}

fn decode_hash(slice: &[u8]) -> NodeHash {
    let mut arr = [0u8; HASH_LEN];
    arr.copy_from_slice(slice);
    NodeHash::from_bytes(arr)
}

pub(crate) type LoadedState = (BTreeMap<NodeId, NodeRecord>, BTreeMap<NodeId, NodeHash>);

pub(crate) struct RedbStore {
    db: Database,
}

impl RedbStore {
    /// Abre o crea la base de datos embebida e inicializa las tablas del SMG.
    pub(crate) fn open(path: &Path) -> Result<Self, SmgError> {
        let db = Database::create(path).map_err(|e| SmgError::Storage(e.to_string()))?;
        let write_txn = db
            .begin_write()
            .map_err(|e| SmgError::Storage(e.to_string()))?;
        {
            let _ = write_txn
                .open_table(NODES_TABLE)
                .map_err(|e| SmgError::Storage(e.to_string()))?;
            let _ = write_txn
                .open_table(VERIFIED_TABLE)
                .map_err(|e| SmgError::Storage(e.to_string()))?;
        }
        write_txn
            .commit()
            .map_err(|e| SmgError::Storage(e.to_string()))?;
        Ok(Self { db })
    }

    /// Carga todos los hashes de nodos y registros de verificación desde disco.
    pub(crate) fn load(&self) -> Result<LoadedState, SmgError> {
        let read_txn = self
            .db
            .begin_read()
            .map_err(|e| SmgError::Storage(e.to_string()))?;

        let mut records = BTreeMap::new();
        let nodes_table = read_txn
            .open_table(NODES_TABLE)
            .map_err(|e| SmgError::Storage(e.to_string()))?;
        for entry in nodes_table
            .iter()
            .map_err(|e| SmgError::Storage(e.to_string()))?
        {
            let (k, v) = entry.map_err(|e| SmgError::Storage(e.to_string()))?;
            let id = k.value();
            let rec = NodeRecord::decode(id, v.value())?;
            records.insert(NodeId::new(id), rec);
        }

        let mut verified = BTreeMap::new();
        let verified_table = read_txn
            .open_table(VERIFIED_TABLE)
            .map_err(|e| SmgError::Storage(e.to_string()))?;
        for entry in verified_table
            .iter()
            .map_err(|e| SmgError::Storage(e.to_string()))?
        {
            let (k, v) = entry.map_err(|e| SmgError::Storage(e.to_string()))?;
            let id = k.value();
            let raw = v.value();
            if raw.len() != HASH_LEN {
                return Err(SmgError::CorruptRecord(format!(
                    "Hash verificado inválido para '{id}': se esperaban {HASH_LEN} bytes, se obtuvieron {}",
                    raw.len()
                )));
            }
            verified.insert(NodeId::new(id), decode_hash(raw));
        }

        Ok((records, verified))
    }

    /// Reemplaza atómicamente ambas tablas en una única transacción de escritura.
    pub(crate) fn save(
        &self,
        records: &BTreeMap<NodeId, NodeRecord>,
        verified: &BTreeMap<NodeId, NodeHash>,
    ) -> Result<(), SmgError> {
        let write_txn = self
            .db
            .begin_write()
            .map_err(|e| SmgError::Storage(e.to_string()))?;

        let _ = write_txn
            .delete_table(NODES_TABLE)
            .map_err(|e| SmgError::Storage(e.to_string()))?;
        let _ = write_txn
            .delete_table(VERIFIED_TABLE)
            .map_err(|e| SmgError::Storage(e.to_string()))?;

        {
            let mut nodes_table = write_txn
                .open_table(NODES_TABLE)
                .map_err(|e| SmgError::Storage(e.to_string()))?;
            for (id, rec) in records {
                let encoded = rec.encode();
                nodes_table
                    .insert(id.as_str(), encoded.as_slice())
                    .map_err(|e| SmgError::Storage(e.to_string()))?;
            }

            let mut verified_table = write_txn
                .open_table(VERIFIED_TABLE)
                .map_err(|e| SmgError::Storage(e.to_string()))?;
            for (id, hash) in verified {
                verified_table
                    .insert(id.as_str(), hash.as_bytes().as_slice())
                    .map_err(|e| SmgError::Storage(e.to_string()))?;
            }
        }

        write_txn
            .commit()
            .map_err(|e| SmgError::Storage(e.to_string()))?;
        Ok(())
    }
}
