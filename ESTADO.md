# Formalizar ATL en Lean · Punto de reanudación

**Última revisión:** 9 de diciembre de 2026. **Fase:** revisión matemática y bibliográfica. **Siguiente paso:** auditar la metateoría deductiva de ATL clásica y precisar los enunciados de validez, completitud y propiedad de modelo finito.

## Acuerdos de alcance

El producto es una biblioteca Lean independiente, de acceso público y licencia abierta, con explicaciones, fuentes, ejemplos importables e instrucciones reproducibles dentro del repositorio. La referencia de «ATL clásica» es Alur, Henzinger y Kupferman (JACM, 2002). Las clases de modelos o lenguajes distintos deben identificarse explícitamente. Path1 y Path2 pertenecen a otros proyectos activos. Solo se consultan para responder preguntas concretas, citando la revisión leída.

## Evidencia disponible

| Tema | Estado y evidencia |
|---|---|
| Clase de modelos | AHK §2.1 exige estados finitos. Goranko y van Drimmelen, observación 2, admiten estados infinitos para el despliegue en árbol y relacionan satisfacibilidad con el caso finito mediante la propiedad de modelo finito. |
| Lenguaje | En la sintaxis original las modalidades estratégicas gobiernan X, G o U. Para la diferencia de expresividad al añadir release bajo cuantificación estratégica, véase Laroussinie, Markey y Oreiby, teorema 4.3. |
| Dominio de las estrategias | En AHK §3.2 una estrategia está definida sobre secuencias de estados no vacías. Restringirla a historias legales preserva sus ejecuciones compatibles. Para extenderla, en cada historia ilegal se asigna a cada agente la acción legal numerada 1 en el último estado. Es una reconstrucción en papel en el modelo de AHK. |
| Localidad de X | [Demostración en papel](docs/semantica/localidad-de-X.md) contrastada con AHK §3.2, p. 686, y Goranko–van Drimmelen §2.3, defs. 5–8. Pendiente de verificación Lean. |
| G, U y decisión finita | [Pruebas en papel y ejemplo calculado](docs/semantica/puntos-fijos-G-U.md). Mayor punto fijo para seguridad, menor punto fijo para hasta fuerte, estrategias posicionales testigo y terminación sobre modelos finitos. Contraste exhaustivo adicional en modelos de dos estados. Verificación Lean pendiente. |
| Lean | Existe un prototipo local exploratorio con dos lemas sobre el predecesor controlable. Su compilación está pendiente. Las verificaciones efectuadas en los repositorios de tesis pertenecen exclusivamente a aquellos desarrollos. |

## Problema abierto para la siguiente sesión

Extraer de Goranko–van Drimmelen la definición del cálculo y los enunciados exactos de corrección, completitud y propiedad de modelo finito. Registrar lenguaje, clase de modelos y dependencias y distinguir derivabilidad, validez, satisfacibilidad y decisión en un modelo dado. El siguiente bloque comienza por las fuentes, antes de fijar la arquitectura Lean.

## Cómo continuar en un chat nuevo

Leer este archivo en la rama de trabajo y comprobar el último commit. Retomar el problema abierto y revisar sus fuentes. Cada checkpoint debe indicar qué cuestión se cerró, su evidencia y qué queda pendiente. Registrar una verificación Lean con revisión y resultado de compilación. El historial Git permite reconstruir las decisiones anteriores.

[Alur, Henzinger y Kupferman (2002)](https://www.cis.upenn.edu/~alur/Jacm02.pdf) · [Goranko y van Drimmelen (2006)](https://doi.org/10.1016/j.tcs.2005.07.043) · [Laroussinie, Markey y Oreiby (2008)](https://lmcs.episciences.org/826)
