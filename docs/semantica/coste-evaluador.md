# Coste del evaluador finito

En el estado $s$, el agente $a$ dispone de $d_a(s)$ acciones legales. Escribimos $D_s=\prod_a d_a(s)$ y $m=\sum_s D_s$. Una entrada de la tabla es un par formado por el estado y un perfil completo de acciones. Dos perfiles que llevan al mismo sucesor cuentan como dos entradas. Esta es la medida de transiciones de AHK §2.1. El número de estados es $q$. [Alur, Henzinger y Kupferman (2002)](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=7)

## Qué cuenta Lean

`FiniteCGS.cpreStats` devuelve el booleano y el número de consultas a la transición en la búsqueda con cortocircuito. Cada consulta cuenta una evaluación de la transición con un perfil completo. Una respuesta fuera del objetivo descarta la jugada propuesta. Una jugada cuyas respuestas quedan dentro del objetivo termina la búsqueda con éxito. Las listas de ambos lados se construyen una vez por búsqueda en el código fuente.

`cpreStats_spec` demuestra que el resultado coincide con `cpreBool` y que el contador es a lo sumo $D_s$. La lista de cada lado tiene longitud igual al producto de los números de acciones de sus miembros. Su producto es $D_s$ para cualquier coalición, incluidas la vacía y la total. En la tabla inicial de los bits hay cuatro entradas. Para garantizar la igualdad, el primer jugador por sí solo consulta tres y obtiene falso. La gran coalición consulta una y obtiene verdadero. [Teorema](../../ATL/Model/FinitePredecessor.lean) · [Ejemplo](../../ATL/Examples/MatchingBits.lean)

## Presupuesto por fórmula

Sea $n_X$ el número de apariciones de X en el árbol sintáctico, y análogamente $n_G$ y $n_U$. La siguiente cuenta se obtiene de las ecuaciones del evaluador y del teorema local. Los operandos compuestos se calculan y tabulan antes de reutilizar sus valores. Las valoraciones atómicas se suministran como decisiones.

| Construcción | Rondas de predecesor propias | Máximo de consultas propias a la transición |
|---|---:|---:|
| Átomo, negación o disyunción | 0 | 0 |
| X | 1 | $m$ |
| G o U | $q$ | $qm$ |

Cada ronda visita los estados y las condiciones booleanas pueden omitir una búsqueda. Sumando por apariciones, el presupuesto para una evaluación completa es $m(n_X+q(n_G+n_U))$ consultas. En particular, con $q$ estados, una acción por agente y un átomo verdadero en todos los estados, G aplicado al átomo efectúa $q$ rondas aun cuando la región ya es estable desde el inicio. En cada ronda se examina el único perfil de cada estado. Aquí $m=q$ y se realizan $q^2$ consultas.

El contador mide las llamadas directas del evaluador a la transición. El tiempo total depende además de construir las listas de perfiles, acceder a sus componentes, decidir pertenencia y etiquetas, ejecutar la función de transición y reservar las tablas booleanas. La interfaz Lean admite funciones de transición suministradas por el usuario con coste propio. El teorema mecanizado cubre la búsqueda local. El presupuesto global anterior es una derivación sobre la implementación. [Evaluador](../../ATL/Model/FiniteCheck.lean)

## Relación con el teorema 5.2 de AHK

Para una tabla explícita con $m$ transiciones y una fórmula de longitud $\ell$, AHK demuestran que existe una implementación de tiempo $O(m\ell)$. En la proposición 5.1 construyen, para cada coalición relevante, un juego por turnos cuyos estados intermedios representan sus elecciones. La prueba del teorema 5.2 usa algoritmos lineales de alcanzabilidad e invariancia sobre ese juego de tamaño $O(m)$. La evaluación por rondas aquí verificada comparte las ecuaciones de punto fijo de la figura 3. Obtener la cota temporal del artículo requiere justificar también la representación y el procesamiento lineal de cada objetivo. [AHK, §5.1, proposición 5.1 y teorema 5.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=24)
