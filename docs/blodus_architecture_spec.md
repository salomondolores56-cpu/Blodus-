# Especificación Técnica y Arquitectura del Lenguaje de Programación **Blodus** (RFC-0001)

> **Propósito de este documento:** Este archivo sirve como constructo arquitectónico y especificación maestra para el diseño e implementación de **Blodus**. Está redactado para que cualquier ingeniero de compiladores o agente de IA pueda tomarlo como base en una nueva sesión y comenzar el desarrollo del compilador, el transpilador inicial (MVP) y el entorno de ejecución sin pérdida de contexto.

## 1. Visión General y Tesis Central

**Blodus** es un lenguaje de programación de sistemas determinista, de alto rendimiento, verificado formalmente y diseñado nativamente para ser escrito, mantenido y parcheado por **agentes de Inteligencia Artificial** con mínima fricción y mínimo consumo de tokens.

### 1.1. Síntesis de Paradigmas

Blodus combina tres pilares tecnológicos en un solo ecosistema:

1. **De Rust:** Seguridad de memoria sin recolector de basura (*Zero-Cost Abstractions*), concurrencia libre de condiciones de carrera y rendimiento cercano al metal (*bare-metal*).

2. **De Blood:** Compilación incremental ultrarrápida, sistema explícito de efectos/recursos y un grafo de **memoria semántica reservada** que evita reprocesar código intacto y reduce drásticamente el consumo de tokens al operar con LLMs.

3. **De Rattle:** Verificación formal completa integrada en el compilador mediante tipos dependientes y contratos matemáticos (`requires`, `ensures`, `invariant`) que demuestran la corrección del código antes de su ejecución.

### 1.2. Dominios Objetivo

Blodus no es un lenguaje de propósito general genérico; está optimizado específicamente para dos escenarios extremos:

1. **Simulaciones Masivas y Juegos de Estrategia "Sin Pantallas de Carga":** Capacidad para simular millones de entidades, economías y agentes concurrentes sin colapsar el motor, arrancando instantáneamente mediante volcado directo en memoria (`mmap` / memoria mapeada).

2. **Ciberseguridad Autónoma contra Ataques Multi-Agente IA:** Un entorno blindado donde agentes defensivos pueden generar, demostrar matemáticamente e inyectar contramedidas en caliente (*hot-patching*) ante ataques coordinados y polimórficos, sin detener el servicio ni introducir nuevas vulnerabilidades.

### 1.3. Soporte Multiplataforma Unificado (Windows, Linux y macOS)

Blodus está diseñado desde el día uno bajo la filosofía **"un solo código base, compilación nativa universal"** para **Windows (x86_64/ARM64)**, **Linux (x86_64/ARM64)** y **macOS (Apple Silicon/Intel)**:

* **Capa de Abstracción de Sistema Operativo (PAL - *Platform Abstraction Layer*):** El usuario escribe la misma aplicación en Blodus una sola vez. El compilador y el runtime abstraen automáticamente las diferencias críticas del sistema operativo:
  * **Memoria Mapeada (Zero-Load):** Usa `mmap` en Linux/macOS y `CreateFileMapping` / `MapViewOfFile` en Windows de forma transparente.
  * **Parches en Caliente (*Hot-Patching*):** Gestiona la carga atómica de módulos dinámicos nativos (`.dll` en Windows, `.so` en Linux, `.dylib` en macOS) o código JIT en memoria ejecutable respetando las políticas de seguridad de cada SO (como *Hardened Runtime / W^X* en macOS).
  * **Red y Hilos:** Abstracción unificada sobre `io_uring`/`epoll` (Linux), `kqueue` (macOS) y `IOCP` (Windows).
* **Compilación Cruzada (*Cross-Compilation*):** El objetivo final es que `blodusc` pueda generar binarios para los tres sistemas operativos desde una sola máquina sin configuraciones complejas.

### 1.4. Licencia y Propiedad Intelectual

* **Licencia:** Código abierto bajo licencia dual **MIT** (`LICENSE-MIT`) o **Apache-2.0** (`LICENSE-APACHE`), a elección del usuario (estándar del ecosistema Rust).

* **Alojamiento:** Repositorio público en GitHub abierto a clones, forks, issues y contribuciones según `CONTRIBUTING.md`.

## 2. Arquitectura del Compilador y Memoria Semántica Reservada

El principal desafío de Blodus es integrar la verificación formal completa de Rattle sin destruir la velocidad de iteración de Blood ni disparar el costo en tokens para los agentes de IA. Blodus acepta un tiempo de compilación ligeramente superior al promedio a cambio de **cero errores en tiempo de ejecución**, mitigando el costo mediante persistencia incremental.

### 2.1. Pipeline de Compilación

El compilador (`blodusc`) sigue una arquitectura modular en seis etapas:

1. **Frontend (Lexer & Parser):** Genera un Árbol de Sintaxis Abstracta (AST) tolerante a errores, diseñado para devolver diagnósticos estructurados en JSON legibles por máquinas.

2. **HIR & Graph Hasher:** Convierte el AST en una Representación Intermedia de Alto Nivel (HIR) y calcula un hash criptográfico (BLAKE3) por cada función, estructura y contrato.

3. **Grafo de Memoria Semántica (SMG - *Reserved Memory*):** Compara los hashes actuales contra la caché persistente en disco/RAM. Todo nodo cuyo hash y cuyas dependencias de contrato no hayan cambiado se marca como **Congelado/Verificado** y se omite en las siguientes fases.

4. **Verificador de Propiedad y Efectos (Rust/Blood Pass):** Valida reglas de memoria (tipos afines/propiedad) y verifica que ninguna función invoque efectos externos no declarados.

5. **Motor de Verificación Formal (Rattle Pass):** Traduce los contratos (`requires`, `ensures`, `invariant`, `decreases`) de los nodos modificados a obligaciones de prueba (*Verification Conditions*) y los resuelve mediante un backend SMT (Z3 o CVC5).

6. **Backend y Borrado de Pruebas (*Proof Erasure*):** Una vez demostrados los contratos, el compilador elimina las comprobaciones de límites (*bounds checks*) y aserciones redundantes, generando código máquina optimizado (transpilación a Rust en el MVP; generación nativa multiplataforma vía LLVM/Cranelift en producción).

### 2.2. Mecanismo de Ahorro de Tokens (*Context Slicing*)

Para evitar que un agente de IA tenga que leer un repositorio entero en cada cambio, `blodusc` expone un comando de interfaz para máquinas (`blodusc slice <nodo_id>`):

* **Funcionamiento:** Cuando se modifica una función $F$, el SMG extrae únicamente el cuerpo de $F$ y las **firmas + contratos** (nunca los cuerpos) de las funciones adyacentes que $F$ invoca o que invocan a $F$.

* **Resultado:** El agente de IA recibe un contexto mínimo, matemáticamente suficiente para razonar sobre el cambio sin consumir tokens en código ya verificado y reservado en memoria.

## 3. Sistema de Tipos, Memoria, Efectos y Contratos

### 3.1. Gestión de Memoria Determinista

* **Sin Recolector de Basura (No GC):** Cero pausas impredecibles.

* **Propiedad y Regiones Simplificadas:** Adopta la semántica de movimiento (*move semantics*) de Rust, pero reemplaza las anotaciones complejas de *lifetimes* por **arenas regionales y referencias generacionales verificadas estáticamente** siempre que sea posible, reduciendo la fricción para los agentes de IA.

### 3.2. Sistema Explícito de Efectos (*Capabilities*)

Toda función en Blodus es **pura por defecto** (determinista y sin efectos secundarios). Para interactuar con el exterior, debe declarar sus capacidades explícitamente mediante la cláusula `uses(...)`:

* `uses(mem_alloc)`: Asignación dinámica de memoria.

* `uses(net)`: Acceso a red/sockets.

* `uses(disk)`: Lectura/escritura en almacenamiento.

* `uses(clock)`: Acceso al reloj del sistema (prohibido en el núcleo determinista de simulación).

* `uses(rng)`: Generación de números aleatorios (debe recibir una semilla determinista en simulaciones).

### 3.3. Contratos Formales y Tipos Dependientes (Componente Rattle)

Las funciones y tipos pueden restringirse matemáticamente:

* **Tipos refinados:** `type Porcentaje = u8 where self <= 100;`

* **Precondiciones (`requires`):** Lo que el llamador debe demostrar antes de invocar la función.

* **Postcondiciones (`ensures`):** Lo que la función garantiza al retornar.

* **Invariantes (`invariant`):** Propiedades que una estructura de datos o bucle mantiene en todo momento.

* **Terminación (`decreases`):** Demuestra matemáticamente que un bucle o recursión siempre termina (evitando cuelgues infinitos y ataques de denegación de servicio).

## 4. Subsistema 1: Simulación Masiva y "Cero Pantallas de Carga"

Diseñado para motores de estrategia a gran escala capaces de procesar $O(10^6)$ o más entidades simultáneas en tiempo real en Windows, Linux y macOS.

### 4.1. Diseño Orientado a Datos (ECS Nativo)

En lugar de depender de librerías externas de Entidad-Componente-Sistema (ECS), Blodus lo integra como ciudadano de primera clase en el lenguaje:

* **Disposición SoA (*Structure of Arrays*):** El compilador organiza automáticamente los componentes de millones de entidades en bloques contiguos de memoria alineados a caché (64 bytes), permitiendo vectorización automática (**SIMD / AVX-512 / NEON**) y ejecución paralela sin bloqueos (*lock-free*) en todos los núcleos de la CPU o cómputo en GPU.

* **Paralelismo Verificado:** Como cada `system` declara explícitamente qué componentes lee (`read`) y cuáles escribe (`write`), el compilador construye un grafo de ejecución paralelo óptimo en tiempo de compilación, garantizando matemáticamente la ausencia de *data races*.

### 4.2. Arquitectura "Sin Pantallas de Carga" (*Zero-Load Runtime*)

Para eliminar los tiempos de carga al iniciar o cambiar de estado en una simulación masiva:

1. **Instantáneas Mapeadas en Memoria:** El estado completo del mundo reside en una o más arenas de memoria contiguas con formato binario fijo (Little-Endian estandarizado entre Windows/Linux/macOS) y sin punteros absolutos (usando *offsets* relativos o índices generacionales).

2. **Arranque Instantáneo:** Al abrir el ejecutable, la capa PAL mapea el archivo de estado directamente a la RAM virtual. No hay *parsing* de JSON/XML ni deserialización lenta; el mundo está listo para simular en milisegundos.

3. **Copy-on-Write (CoW) y Rebobinado:** Permite guardar partidas o crear ramas de simulación instantáneas duplicando solo las páginas de memoria modificadas.

## 5. Subsistema 2: Defensa Cibernética Autónoma contra Ataques Multi-Agente IA

Diseñado para entornos críticos expuestos a enjambres de IA ofensiva que buscan vulnerabilidades *zero-day*, saturan recursos o mutan sus vectores de ataque en milisegundos.

### 5.1. Blindaje de Superficie de Ataque

* **Inmunidad por Construcción:** La combinación de Rust + Rattle elimina desbordamientos de búfer, *use-after-free*, desbordamientos de enteros (*integer overflows*) y saltos de lógica en control de acceso.

* **Límites de Cómputo Demostrables:** Las rutinas de red y análisis de paquetes deben demostrar complejidad acotada (mediante `decreases`), neutralizando ataques de complejidad algorítmica (como ReDoS o *hash flooding*).

### 5.2. Pipeline de Contramedidas en Caliente (*Verified Hot-Patching*)

Cuando un sistema de telemetría detecta un ataque coordinado por múltiples IAs:

1. **Aislamiento de Contexto:** El runtime exporta el *Context Slice* del módulo de red/defensa afectado al agente defensivo (consumo mínimo de tokens).

2. **Generación de Parche:** El agente defensivo escribe una nueva regla de filtrado o aislamiento en Blodus.

3. **Verificación Matemática Local:** `blodusc` verifica únicamente el parche contra los invariantes globales del sistema (demostrando que el parche no tumbará el servicio principal, no bloqueará tráfico legítimo crítico y no filtrará memoria).

4. **Inyección Atómica en Vivo:** El runtime compila el parche a código máquina nativo para el SO anfitrión y lo intercambia en memoria activa usando **RCU (*Read-Copy-Update*)** o reclamación basada en épocas, aplicando la defensa en milisegundos sin reiniciar el proceso ni desconectar usuarios.

## 6. Sintaxis Preliminar (Ejemplos de Referencia)

### Ejemplo A: Sistema de Simulación Masiva (ECS + Contratos + Paralelismo)

```
// Definición de componentes en memoria contigua (SoA automático)
component Posicion { x: f32, y: f32 }
component Velocidad { vx: f32, vy: f32 }
component Energia { valor: f32 where self >= 0.0 }

// Sistema puro, determinista y paralelizable por el compilador
system actualizar_unidades(
    dt: f32 where dt > 0.0 && dt <= 1.0,
    query: [write Posicion, read Velocidad, write Energia]
)
    uses(none) // Garantiza determinismo puro (sin red, disco ni reloj)
    ensures forall u in query => u.Energia.valor >= 0.0
{
    // El compilador vectoriza (SIMD) y distribuye en hilos automáticamente
    parallel for u in query {
        if u.Energia.valor > 0.0 {
            u.Posicion.x += u.Velocidad.vx * dt;
            u.Posicion.y += u.Velocidad.vy * dt;
            u.Energia.valor = max(0.0, u.Energia.valor - (0.1 * dt));
        }
    }
}
```

### Ejemplo B: Parche Defensivo en Caliente contra Ataque Multi-Agente

```
// Módulo marcado como actualizable en caliente (RCU)
hot_module filtro_trafico {

    type Paquete = struct {
        origen_ip: u128,
        entropia: f32 where self >= 0.0 && self <= 8.0,
        tamanio: u16
    };

    // Contramedida generada por IA defensiva y verificada antes de inyectar
    fn evaluar_amenaza(p: read Paquete, tasa_rafaga: u32) -> Accion
        uses(none)
        requires p.tamanio <= 1500
        ensures (tasa_rafaga > 10000 && p.entropia > 7.5) ==> result == Accion::Aislar
    {
        if tasa_rafaga > 10000 && p.entropia > 7.5 {
            return Accion::Aislar;
        }
        return Accion::Permitir;
    }
}
```

## 7. Hoja de Ruta de Implementación y Autohospedaje (*Bootstrapping*)

Blodus utiliza **Rust como andamiaje inicial** para acelerar el desarrollo y validar el diseño, con el objetivo explícito de **desmontar Rust al final** para que Blodus sea 100% independiente y se compile a sí mismo.

### Fase 0: Cimientos, Multiplataforma y Gramática Formal

* Configurar repositorio público en GitHub con licencia dual **MIT / Apache-2.0** (`LICENSE`, `LICENSE-MIT`, `LICENSE-APACHE`) y matriz de pruebas CI/CD para **Windows, Linux y macOS**.
* Definir la gramática formal en EBNF para el núcleo mínimo de Blodus (tipos básicos, `fn`, `component`, `system`, `uses`, `requires`, `ensures`).
* Iniciar `blodusc` (Etapa 0) escrito en **Rust** aprovechando `z3`, `blake3` y soporte multiplataforma nativo.

### Fase 1: MVP Transpilador a Rust + Verificador Básico

* Implementar Lexer, Parser y AST con salida de errores en JSON.
* Implementar el verificador de efectos (`uses`).
* Conectar un subconjunto de contratos (`requires`/`ensures` aritméticos) al solver SMT **Z3**.
* **Backend MVP:** Transpilar el código Blodus verificado a **Rust optimizado**, delegando la compilación final multiplataforma a `rustc` para validar la arquitectura rápidamente.

### Fase 2: Grafo de Memoria Semántica (SMG) y CLI para IA

* Implementar el sistema de hashing incremental (BLAKE3) por nodo HIR.
* Guardar el grafo de estado y pruebas verificadas en una base de datos embebida rápida (ej. `redb` o `sled`).
* Construir el comando `blodusc slice` para exportar contextos mínimos a agentes de IA y medir la reducción de tokens.

### Fase 3: Runtime Multiplataforma (PAL), Simulación Masiva y Hot-Patching

* Implementar la capa PAL unificada para Windows, Linux y macOS.
* Implementar el generador de memoria SoA para `component` y `system`, y el cargador de instantáneas mapeadas en memoria para arranque sin pantallas de carga.
* Implementar el motor de carga dinámica y RCU para `hot_module`, probando la inyección de parches defensivos en vivo en los tres sistemas operativos.

### Fase 4: Backend Nativo y Desmontaje de Rust (*Self-Hosting*)

1. **Eliminación del transpilador:** Reemplazar la generación de código Rust por generación directa de código máquina nativo multiplataforma (Cranelift para compilación rápida en desarrollo / LLVM para máxima optimización en producción).
2. **Reescritura del compilador en Blodus (Etapa 1):** Reescribir el código fuente de `blodusc` utilizando el propio lenguaje Blodus (beneficiándose de sus propios contratos Rattle y memoria semántica).
3. **Autohospedaje completo (Etapa 2):** Compilar el nuevo `blodusc` (escrito en Blodus) usando el compilador anterior, y luego usar el binario resultante para compilarse a sí mismo. Una vez verificado que ambos binarios son deterministamente idénticos, **se desmonta y elimina por completo la dependencia de Rust**.

## 8. Instrucciones de Handoff (Para el Siguiente Agente / Conversación)

Si estás leyendo este documento como inicio de una nueva conversación para construir **Blodus**, sigue estas directivas:

1. **No rediseñes la arquitectura base** a menos que detectes una contradicción matemática o técnica insalvable; en ese caso, repórtala y propón una corrección puntual.
2. **Mantén la compatibilidad multiplataforma desde el primer archivo:** Ningún código de la Fase 0 en adelante debe asumir rutas, llamadas al sistema o librerías exclusivas de un solo SO sin pasar por la capa PAL.
3. **Comienza por la Fase 0 y Fase 1:** Propón la estructura de directorios del proyecto en Rust (`Cargo.toml`, módulos `lexer`, `parser`, `smg`, `verifier`, `pal`, `codegen_rust`) y comienza escribiendo la gramática EBNF y el parser del núcleo mínimo.
4. **Prioriza el formato amigable para máquinas:** Todos los errores del compilador y las salidas del SMG deben ser estructurados, deterministas y concisos.
