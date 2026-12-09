# Seguridad y hasta fuerte en ATL clásica

**Demostración en papel.** Probamos las caracterizaciones de $\langle\!\langle A\rangle\!\rangle G\varphi$ y $\langle\!\langle A\rangle\!\rangle(\varphi\,U\,\psi)$ desde la semántica de estrategias. Deducimos dos procedimientos sobre modelos finitos. [El mayor punto fijo de G está verificado en Lean](../../ATL/Game/Always.lean) por su ecuación de punto fijo y su propiedad de maximalidad. La prueba funciona también en espacios de estados infinitos. [Lean verifica el menor punto fijo de U en los CGS finitos](../../ATL/Model/FiniteUntil.lean), caracterización que aparece en la traducción de ATL al cálculo µ alternante en la [prueba del teorema 6.1 de AHK](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=31).

## Hipótesis y operador de un paso

Fijamos un CGS finito en el sentido de Alur, Henzinger y Kupferman (AHK), con estados $Q$, una coalición $A$, acciones legales no vacías, elecciones simultáneas y transición total. Usamos estrategias puras sobre historias de estados con información perfecta, sin condiciones de equidad. Sean $P,T\subseteq Q$. En la aplicación a fórmulas, $P$ y $T$ son los conjuntos de estados que satisfacen $\varphi$ y $\psi$ respectivamente. Así se admiten subfórmulas estratégicas anidadas.

Escribimos $C(Z)$ para el predecesor controlable de $Z$ por $A$: desde el estado actual existe una jugada de $A$ cuyas extensiones conjuntas llevan todas a $Z$. Es monótono por inclusión, ya que el mismo testigo sirve al ampliar el objetivo. El [lema del primer paso](localidad-de-X.md) identifica esos sucesores con los primeros pasos de caminos compatibles. Cada historia compatible se puede prolongar indefinidamente siguiendo la estrategia de la coalición y escogiendo la acción legal 1 para los demás agentes.

## Seguridad: mayor punto fijo

Sea $W_G$ la región desde la cual existe una estrategia que mantiene $P$ en todos los instantes de todos sus caminos, incluido el instante cero. Definimos $H(Z)=P\cap C(Z)$.

**Teorema.** $W_G=\nu Z.\,(P\cap C(Z))$.

1. **La región ganadora es postfija**, es decir, $W_G\subseteq H(W_G)$. Sea $s\in W_G$ y sea $F$ una estrategia ganadora. Existe un camino compatible, luego $s\in P$. Consideremos su jugada $F([s])$. Cada sucesor compatible $t$ también pertenece a $W_G$. En efecto, desde $t$ se sigue la estrategia residual que recuerda el prefijo anterior $s$: para una historia que empieza en $t$, se consulta $F$ anteponiéndole $s$. En las demás historias se elige una acción legal por defecto. Todo camino compatible con esta estrategia desde $t$ se puede prefijar con $s$, usando la extensión conjunta que realizaba el primer paso a $t$. El camino prefijado es compatible con $F$, así que su cola permanece en $P$. Esto prueba $s\in C(W_G)$ aun cuando $F$ dependa del historial.
2. **Cada región postfija es ganadora.** Si $Z\subseteq H(Z)$, para cada $u\in Z$ seleccionamos una jugada que mantenga todos los sucesores en $Z$. Como el juego es finito, basta una selección finita de testigos. La estrategia que consulta esa jugada en el estado actual, y usa acciones por defecto fuera de $Z$, es posicional. Por inducción sobre el tiempo, desde $Z$ cada camino compatible permanece en $Z\subseteq P$. Por tanto $Z\subseteq W_G$.
3. **La maximalidad da la igualdad.** Por monotonía, aplicar $H$ a $W_G\subseteq H(W_G)$ hace de $H(W_G)$ otra región postfija. Por el punto 2, $H(W_G)\subseteq W_G$. Resulta que $W_G$ es fijo y contiene a todo punto fijo.

## Hasta fuerte: menor punto fijo

Sea $W_U$ la región desde la que una misma estrategia garantiza, para cada camino compatible, un instante $i\ge 0$ en que se cumple $T$ y el cumplimiento de $P$ en todos los instantes $j<i$. El instante puede variar de un camino a otro. Definimos $K(Z)=T\cup(P\cap C(Z))$.

**Teorema.** $W_U=\mu Z.\,(T\cup(P\cap C(Z)))$.

Construimos capas $L_0=T$, $L_{n+1}=K(L_n)$. Son crecientes porque $T\subseteq K(T)$ y $K$ es monótono. La finitud de $Q$ implica estabilización en un conjunto $L$. Se cumple $K(L)=L$. Para toda región prefija $Y$, es decir, $K(Y)\subseteq Y$, se tiene $T\subseteq Y$ y por inducción $L_n\subseteq Y$ para todo $n$. Así, $L$ es el menor punto fijo. Falta identificarlo con la región estratégica.

1. **Desde $L$ se puede forzar el objetivo.** El rango de $u\in L$ es el primer índice $r$ con $u\in L_r$. Rango cero significa $u\in T$: la fórmula se cumple inmediatamente, aun si $u\notin P$. En cada estado de rango $r>0$ vale $P$ y se puede elegir una jugada que lleve a todos los sucesores a $L_{r-1}$. Al fijar una por estado se obtiene una estrategia posicional, completada con jugadas por defecto donde la obligación ya ha terminado o fuera de $L$. En cualquier camino, el rango disminuye estrictamente hasta alcanzar cero, como máximo tras $r$ pasos. La cota es común; el instante efectivo de llegada puede diferir. Se concluye $L\subseteq W_U$.
2. **Desde fuera de $L$ fracasa cada estrategia candidata.** Fijemos $s\notin L$ y un perfil de la coalición $F$, incluso dependiente de toda la historia. Fuera de $L$ tampoco vale $T$. Mientras el estado $u$ esté fuera de $L$ y satisfaga $P$, la igualdad $K(L)=L$ implica $u\notin C(L)$. Por tanto la jugada prescrita por $F$ admite alguna extensión conjunta que deja el sucesor fuera de $L$. Iteramos con el historial acumulado; se puede fijar la primera extensión en el orden de los perfiles numerados. Si se alcanza un estado fuera de $P$, se prolonga legalmente el camino: ya ha fallado la guarda antes de alcanzar $T$. Si la construcción continúa siempre, el camino nunca alcanza $T$. En ambos casos hay un camino compatible con $F$ que incumple hasta fuerte. Esto prueba $W_U\subseteq L$.

La última dirección construye un camino adverso **para cada estrategia fijada**. No requiere que la coalición complementaria disponga de una única estrategia pura que derrote simultáneamente a todas las estrategias de $A$.

En Lean, [`reachUntil_induction` y `untilLayer_positional`](../../ATL/Game/Until.lean) demuestran la inclusión de la región ganadora en todo conjunto prefijo y construyen una estrategia posicional que garantiza la llegada en a lo sumo n pasos desde la capa n. Estos dos argumentos admiten espacios de estados arbitrarios. La finitud interviene en [`untilLayer_stable`](../../ATL/Model/FiniteUntil.lean): con q estados, un crecimiento estricto de la capa aumenta su cardinalidad y una igualdad entre capas consecutivas persiste. De ahí que la capa q ya sea fija. `satisfies_until_least` identifica esa región con la semántica y `satisfies_until_positional` da una misma estrategia para todos sus estados. El instante de llegada sigue dependiendo del camino. La implementación de un evaluador y su análisis de coste quedan abiertos.

## Cálculo finito y ejemplo reproducible a mano

Con un modelo explícito y acciones enumerables, $C(Z)$ se evalúa examinando jugadas de la coalición y sus extensiones. Para $G$, empezar en $Q$ y repetir $H$ hasta la igualdad. La cadena es descendente y cada región postfija está contenida en todos sus términos; el valor estable es el mayor punto fijo. Para $U$, empezar en $T$ y repetir $K$ hasta la igualdad, como en la prueba anterior. Cada cadena tiene a lo sumo $|Q|$ cambios estrictos. Esto acota las **rondas que cambian el conjunto**; el coste de cada ronda depende de la representación. Con los casos proposicionales habituales y la regla de X, ambas reglas permiten calcular la satisfacción por inducción sobre las subfórmulas.

En el siguiente juego de dos agentes, $A$ contiene al primero. En cada celda aparece el sucesor para cada elección del segundo agente, en el orden 0, 1. Los estados $g,d$ son absorbentes.

| Estado | Primer agente elige 0 | Primer agente elige 1 |
|---|---|---|
| $s$ | $(g,w)$ | $(d,d)$ |
| $w$ | $(g,g)$ | $(w,w)$ |
| $g$ | $(g,g)$ | $(g,g)$ |
| $d$ | $(d,d)$ | $(d,d)$ |

Tomemos $P=\{s,w\}$ y $T=\{g\}$.

| Operador | Conjunto inicial | Tras una ronda | Tras dos rondas (estable) |
|---|---|---|---|
| $G$ | $\{s,w,g,d\}$ | $\{s,w\}$ | $\{w\}$ |
| $U$ | $\{g\}$ | $\{g,w\}$ | $\{g,w,s\}$ |

Desde $w$, la acción 1 mantiene $P$ indefinidamente, mientras que la acción 0 llega al objetivo en un paso. Desde $s$, la acción 0 fuerza $U$: unas ejecuciones llegan a $g$ al primer paso y otras al segundo, eligiendo 0 también en $w$. Ninguna acción inicial en $s$ garantiza $G$.

**Por qué la ecuación de despliegue no basta.** En un estado absorbente $v$ con $P=\{v\}$ y $T=\varnothing$, ambos operadores sobre conjuntos se reducen a la identidad. Tanto $\varnothing$ como $\{v\}$ son puntos fijos. Seguridad es verdadera para siempre y hasta fuerte es falsa para siempre: solo la elección del extremo correcto recupera la semántica.

## Contraste finito adicional

Se comprobó el resultado en los 256 juegos etiquetados con dos estados, dos agentes y dos acciones por agente en cada estado. Hay ocho entradas de transición y dos posibles sucesores por entrada. Para cada juego y cada una de las cuatro coaliciones se comparó la región calculada por iteración con la obtenida enumerando todas las políticas posicionales de esa coalición. En el grafo inducido por cada política se conservan todas las respuestas del adversario.

Para reproducir la comparación, para cada estado inicial y política, recorrer ese grafo. En seguridad, rechazar si es alcanzable un estado fuera de la guarda. Para hasta fuerte, detener con éxito cada rama al entrar en el objetivo; antes de entrar, rechazar si se viola la guarda o la rama repite un estado. Aceptar un estado inicial si alguna política satisface la prueba en todas sus ramas. Comparando conjuntos de estados para todas las guardas y objetivos se obtuvieron 4.096 coincidencias en G y 16.384 en U, sin discrepancias. Esta comprobación contrasta la iteración con políticas posicionales en esa familia de juegos; la suficiencia de tales políticas frente a estrategias sobre historiales se justifica en las demostraciones anteriores.

## Referencias

- R. Alur, T. A. Henzinger y O. Kupferman, *Alternating-Time Temporal Logic*, JACM 49(5), 2002. §3.2, p. 686, para las cláusulas estratégicas; §4.1, figura 3, p. 691, para el algoritmo simbólico por subfórmulas. [Artículo](https://www.cis.upenn.edu/~alur/Jacm02.pdf)
- V. Goranko y G. van Drimmelen, *Complete axiomatization and decidability of Alternating-time temporal logic*, TCS 353, 2006. §3.2.3, lema 17(i–ii), para las dos caracterizaciones de punto fijo. La prueba por capas presentada aquí usa el alcance finito de AHK. [Artículo](https://doi.org/10.1016/j.tcs.2005.07.043)
