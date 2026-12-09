# Qué puede garantizar una coalición

**Alcance.** ATL clásica sobre CGS finitos con información perfecta, estrategias puras sobre historias, acciones simultáneas y transición total. Las leyes de la tabla y los dos contraejemplos están verificados en Lean. La corrección del cálculo completo sigue en papel. Esta nota conecta la semántica con la corrección del cálculo deductivo de Goranko y van Drimmelen en esa clase de modelos.

## Leyes de un paso

Sean $I$ el conjunto de agentes, $Q$ el de estados y $T\subseteq Q$. Escribimos $E_A(T)$ para el conjunto de estados desde los que $A$ puede forzar que el siguiente estado pertenezca a $T$. Por [localidad de X](localidad-de-X.md), en cada estado esto significa que existe **una** jugada de $A$ que funciona para **toda** extensión conjunta legal. Cada jugada parcial admite una extensión: para los agentes restantes basta escoger la acción legal $1$.

| Ley | Prueba en un estado cualquiera |
|---|---|
| $E_A(Q)=Q$ y $E_A(\varnothing)=\varnothing$ | Hay una jugada legal de $A$. Cada extensión produce un sucesor y cualquier jugada tiene al menos una extensión. |
| Si $T\subseteq U$, entonces $E_A(T)\subseteq E_A(U)$. | El mismo testigo garantiza el objetivo más amplio. |
| Si $A\subseteq B$, entonces $E_A(T)\subseteq E_B(T)$. | Completar el testigo de $A$ con la acción 1 de cada miembro de $B\setminus A$. Cualquier extensión de la nueva jugada sigue completando el testigo inicial. |
| Para $A\cap B=\varnothing$, se tiene $E_A(T)\cap E_B(U)\subseteq E_{A\cup B}(T\cap U)$. | Reunir las jugadas testigo. Los dominios disjuntos hacen que la unión sea una jugada válida. Cada extensión conjunta cumple ambos objetivos. |
| $E_A(T)\subseteq Q\setminus E_{I\setminus A}(Q\setminus T)$. | Dos testigos contrarios de coaliciones complementarias formarían un perfil conjunto cuyo único sucesor tendría que pertenecer tanto a $T$ como a su complemento. |
| $E_I(T)=Q\setminus E_{\varnothing}(Q\setminus T)$. | La coalición vacía admite como extensiones todos los perfiles. Negar que todos sus sucesores están fuera de $T$ equivale a que algún perfil completo lleva a $T$, y ese perfil ya es una jugada de $I$. |

La combinación de coaliciones disjuntas corresponde al axioma (S). La incompatibilidad entre garantías opuestas es la *regularidad*. La prueba es semántica; en el cálculo la regularidad también se obtiene de (S) y de la imposibilidad de forzar el objetivo vacío.

En [Coalition.lean](../../ATL/Game/Coalition.lean) se prueban las leyes para predicados de estados y se transportan la monotonía en los agentes, la superaditividad y la regularidad a fórmulas ATL mediante la localidad de X. La conjunción es una abreviatura en la gramática. `not_cpre_compl_iff_responses` hace explícito el orden de los cuantificadores de la modalidad dual. `enforce_implies_cannot_avoid` de Path1 ya establecía la regularidad para fórmulas; aquí también se deriva como corolario de la superaditividad y de la imposibilidad de forzar el conjunto vacío. [Antecedente en Path1](https://github.com/david-arruga/ATL-LEAN/blob/38522f90a0b2c1115db61d56809e2e57ec133aeb/Lean/ATL.lean)

## Dos inferencias que fallan

**Testigos incompatibles.** Un solo agente elige entre dos sucesores absorbentes. En el primero solo vale $p$ y en el segundo solo vale $q$. Desde el estado de elección, el agente puede garantizar $X p$ y puede garantizar $X q$, escogiendo acciones distintas. Ninguna de sus acciones garantiza $X(p\land q)$. Esto impide suprimir en general la condición de que las coaliciones sean disjuntas en (S), incluso si las dos coaliciones coinciden.

**La regularidad tiene una sola dirección en juegos concurrentes.** Dos agentes eligen simultáneamente un bit. El sucesor satisface $p$ cuando los bits coinciden y $\neg p$ cuando difieren. Para cualquier bit del primero hay uno del segundo que difiere. Para cualquier bit del segundo hay uno del primero que coincide. Ninguno de los dos puede garantizar por sí solo su respectivo objetivo. En particular, la imposibilidad del segundo de garantizar $\neg p$ no implica que el primero pueda garantizar $p$. Es la diferencia entre disponer de una respuesta para cada jugada ajena y disponer de una sola jugada que funcione frente a todas.

Lean reproduce la primera obstrucción con el [interruptor](../../ATL/Examples/Switch.lean), usando un átomo y su negación como objetivos incompatibles. El [juego de los dos bits](../../ATL/Examples/MatchingBits.lean) reproduce la tabla inicial de cinco estados de AHK §3.2 y completa los cuatro sucesores con bucles. En ambos casos los contraejemplos se enuncian para la satisfacción de fórmulas.

## De la validez a la corrección del cálculo

Fijemos el lenguaje sobre los agentes y las proposiciones del modelo. Escribimos $\models\chi$ para la validez en todos los estados de todos los modelos de la clase y $\vdash\chi$ para la existencia de una derivación sin premisas en el cálculo citado. El objetivo de **corrección** es $\vdash\chi\Rightarrow\models\chi$.

La definición 27 del preprint precisa los esquemas y reglas. A continuación verificamos sus familias semánticas. Usamos $[A]_X\alpha$ como abreviatura local de $\langle\!\langle A\rangle\!\rangle X\alpha$ y $B\alpha$ como abreviatura de $\langle\!\langle\varnothing\rangle\!\rangle G\alpha$. La modalidad $B$ exige $\alpha$ en todos los estados alcanzables desde el estado evaluado: la coalición vacía admite todos los caminos y, por totalidad, cada prefijo legal puede prolongarse a un camino infinito.

- Los esquemas proposicionales valen por la semántica booleana. Los esquemas de un paso para falsedad, verdad, gran coalición y combinación disjunta se justifican con las leyes de la tabla.
- Los dos esquemas de despliegue (FP) son las igualdades de punto fijo de [seguridad y hasta fuerte](puntos-fijos-G-U.md).
- Los esquemas de **extremalidad** requieren más cuidado: sus premisas van bajo $B$ y solo imponen condiciones en estados alcanzables. Para probarlos en $s$, restringimos el juego al conjunto $R_s$ de estados alcanzables desde $s$. Este conjunto es cerrado bajo todos los sucesores, de modo que siguen disponibles exactamente los mismos perfiles y continuaciones desde cada estado suyo. Las historias que salen en una ejecución desde allí permanecen en $R_s$. Una estrategia del juego restringido se extiende a las demás historias usando acciones por defecto. Por inducción sobre las subfórmulas, se preserva la satisfacción en $R_s$.
- Para **(GFP)**, supóngase desde $s$ que en todo $R_s$ vale $\theta\to(\varphi\land[A]_X\theta)$. Dentro del juego restringido, la extensión de $\theta$ es postfija para el operador de seguridad con guarda $\varphi$. Está por tanto contenida en su mayor punto fijo. Así, en todo $R_s$ vale $\theta\to\langle\!\langle A\rangle\!\rangle G\varphi$, que da la conclusión bajo $B$.
- Para **(LFP)**, la premisa exige en todo $R_s$ que $(\psi\lor(\varphi\land[A]_X\theta))\to\theta$. La extensión de $\theta$ es prefija para hasta fuerte. Su menor punto fijo está contenido en ella, luego en todo $R_s$ vale $\langle\!\langle A\rangle\!\rangle(\varphi\,U\,\psi)\to\theta$. Se obtiene de nuevo la conclusión bajo $B$.
- **Reglas.** Modus ponens preserva la validez por la cláusula de implicación. Dada la validez de $\varphi\to\psi$, la monotonía en el objetivo justifica $[A]_X\varphi\to[A]_X\psi$. Dada la validez de $\varphi$, todos los estados de todos los caminos la satisfacen, lo que justifica la regla de necesitación para $B$. Estas dos últimas reglas se aplican aquí a teoremas.

En [Reachability.lean](../../ATL/Game/Reachability.lean), `satisfies_empty_always_iff_reachable` caracteriza la modalidad universal. Para los dos principios locales se trabaja directamente en el juego original: en G se intersecta el invariante con los estados alcanzables, y en U se usa el predicado «si el estado es alcanzable, pertenece al conjunto prefijo». La clausura de los estados alcanzables bajo cada jugada conjunta justifica ambos argumentos. Queda pendiente codificar los esquemas y reglas como una relación de derivabilidad.

Por inducción sobre una derivación finita, cada línea es válida: es una instancia de esquema válido o se obtiene por una regla que preserva la validez. Esto demuestra la corrección en el alcance finito del proyecto. La completitud, $\models\chi\Rightarrow\vdash\chi$, requiere un argumento distinto. El artículo obtiene un modelo para cada fórmula consistente y establece además la propiedad de modelo finito. Aquí esos dos resultados quedan identificados como dependencias bibliográficas pendientes de reconstrucción.

## Fuentes

- R. Alur, T. A. Henzinger y O. Kupferman, *Alternating-Time Temporal Logic*, JACM 49(5), 2002. §2.1 para las jugadas y la transición, §3.2 para la satisfacción y la dualidad. [Artículo](https://www.cis.upenn.edu/~alur/Jacm02.pdf)
- V. Goranko y G. van Drimmelen, *Complete axiomatization and decidability of Alternating-time temporal logic*, TCS 353, 2006. En el preprint de octubre de 2005, definición 27 (cálculo), proposiciones 28–29 (leyes derivadas y corrección), teoremas 44 y 46 (completitud y modelo finito). [Artículo publicado](https://doi.org/10.1016/j.tcs.2005.07.043) · [Texto consultado](https://paperzz.com/doc/6988002/complete-axiomatization-and-decidability-of-alternating)
