# Formalizar ATL en Lean · Punto de reanudación

**Última revisión:** 9 de diciembre de 2026. **Fase:** formalización incremental contrastada con fuentes primarias y código previo. **Siguiente paso:** formalizar la forma normal y su equivalencia demostrable (proposición 30), y fijar la clausura finita usada en la construcción del modelo.

## Acuerdos de alcance

El producto es una biblioteca Lean independiente, de acceso público y licencia abierta, con explicaciones, fuentes, ejemplos importables e instrucciones reproducibles dentro del repositorio. La referencia de «ATL clásica» es Alur, Henzinger y Kupferman (JACM, 2002). Las clases de modelos o lenguajes distintos deben identificarse explícitamente. Path1 y Path2 pertenecen a otros proyectos activos. Solo se consultan para responder preguntas concretas, citando la revisión leída.

La prioridad es caracterizar con precisión la sintaxis, la semántica y las leyes de ATL clásica. El model checking y la decisión de satisfacibilidad se abordarán como aplicaciones con justificación y formalización propias. Una demostración de completitud puede usar la existencia de un modelo sin tener que implementar un procedimiento de decisión.

## Evidencia disponible

| Tema | Estado y evidencia |
|---|---|
| Clase de modelos | [FiniteCGS](ATL/Model/FiniteCGS.lean) representa la tupla finita de AHK §2.1 mediante índices `Fin` y da su interpretación `toModel`. Goranko y van Drimmelen, observación 2, admiten estados infinitos para el despliegue en árbol y relacionan satisfacibilidad con el caso finito mediante la propiedad de modelo finito. |
| Lenguaje | [La sintaxis Lean](ATL/Formula.lean) recoge las producciones de AHK §3.1. [La satisfacción](ATL/Semantics.lean) interpreta X en el índice 1, G en todos los índices desde 0 y U con un testigo finito por camino y una guarda estrictamente anterior. Los tipos admiten la especialización a los conjuntos finitos de AHK. Para la diferencia de expresividad al añadir release bajo cuantificación estratégica, véase Laroussinie, Markey y Oreiby, teorema 4.3. |
| Dominio de las estrategias | En AHK §3.2 una estrategia está definida sobre secuencias de estados no vacías. Restringirla a historias legales preserva sus ejecuciones compatibles. Para extenderla, en cada historia ilegal se asigna a cada agente la acción legal numerada 1 en el último estado. Es una reconstrucción en papel en el modelo de AHK. |
| Localidad de X | [Demostración en papel](docs/semantica/localidad-de-X.md) contrastada con AHK §3.2, p. 686, y Goranko–van Drimmelen §2.3, defs. 5–8. En Lean, la equivalencia para todo predicado objetivo está verificada en `ATL.Game.strategic_next_iff_cpre`. `ATL.Model.satisfies_next_iff_cpre` aplica el resultado al conjunto de verdad de cualquier subfórmula. |
| G, U y decisión finita | [Pruebas en papel y ejemplo calculado](docs/semantica/puntos-fijos-G-U.md). Mayor punto fijo para seguridad, menor punto fijo para hasta fuerte, estrategias posicionales testigo y terminación sobre modelos finitos. Contraste exhaustivo adicional en modelos de dos estados. [Lean verifica el mayor punto fijo de G](ATL/Game/Always.lean) mediante la ecuación de despliegue y la inclusión de todo conjunto posfijo. [Lean verifica el menor punto fijo de U en los CGS finitos](ATL/Model/FiniteUntil.lean), la estabilización de las capas a más tardar en la capa q y una estrategia posicional común a toda la región ganadora, con plazo q para q estados. La interpretación de este resultado como algoritmo ejecutable y el análisis de coste quedan pendientes. |
| Coaliciones y deducción | [Leyes de un paso, contraejemplos y corrección](docs/semantica/leyes-de-coaliciones.md). Argumento de corrección por inducción sobre las derivaciones sin premisas, para los CGS finitos de AHK. [Las leyes de un paso](ATL/Game/Coalition.lean), la [necesidad de que las coaliciones sean disjuntas](ATL/Examples/Switch.lean), el [fallo del converso de la regularidad](ATL/Examples/MatchingBits.lean) y los [principios de punto fijo sobre estados alcanzables](ATL/Game/Reachability.lean) están verificados. [Derivable.sound](ATL/Deduction/Soundness.lean) prueba por inducción la validez de toda derivación sin premisas en los CGS finitos de la firma. [Derived.lean](ATL/Deduction/Derived.lean) contiene las derivaciones de los diez apartados de la proposición 28. El juego de los dos bits refuta también la derivabilidad de la conversa de la regularidad. |
| Completitud | [Consistency.lean](ATL/Deduction/Consistency.lean) define consistencia sintáctica y satisfacibilidad finita. Demuestra la reducción a existencia de modelos y el lema 31 para familias finitas, incluida la vacía. La construcción del modelo y el lema de verdad siguen pendientes. |
| Lean | Compilación limpia con Lean 4.33.1, auditoría de axiomas y comprobación con `leanchecker` de los módulos del paquete y de ambos módulos de ejemplos. Comandos en el [README](README.md). |

## Problema abierto para la siguiente sesión

El bloque de sintaxis y satisfacción queda cerrado. Frente a `ATLForm` y `models` de Path1 (revisión `38522f90`), usamos las seis producciones de AHK y definimos X, G y U por estrategias. Las constantes primitivas de Path1 son una ampliación de esa gramática. X recupera la lectura local de Path1 mediante un teorema.

Retomar la forma normal del artículo y su equivalencia demostrable (proposición 30). Cotejar con las definiciones 21–24 la distinción entre eventualidades e invariantes y la clausura extendida, que toma combinaciones booleanas positivas hasta equivalencia tautológica. Antes de construir el árbol, especificar las dos condiciones locales de la definición 32, incluida la dependencia de la respuesta en la condición negativa. El lema 31 ya garantiza consistencia de las obligaciones sucesoras reunidas bajo sus hipótesis. Quedan la construcción local, la realización de eventualidades, el lema de verdad y la obtención de un modelo finito.

## Cómo continuar en un chat nuevo

Leer este archivo en la rama de trabajo y comprobar el último commit. Retomar el problema abierto y revisar sus fuentes. Cada checkpoint debe indicar qué cuestión se cerró, su evidencia y qué queda pendiente. Registrar una verificación Lean con revisión y resultado de compilación. El historial Git permite reconstruir las decisiones anteriores.

[Alur, Henzinger y Kupferman (2002)](https://www.cis.upenn.edu/~alur/Jacm02.pdf) · [Goranko y van Drimmelen (2006)](https://doi.org/10.1016/j.tcs.2005.07.043) · [Laroussinie, Markey y Oreiby (2008)](https://lmcs.episciences.org/826)
