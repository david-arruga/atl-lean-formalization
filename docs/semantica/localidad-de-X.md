# Localidad del operador estratégico X

**Verificado en Lean 4.33.1.** [`ATL.Game.strategic_next_iff_cpre`](../../ATL/Game/Next.lean) demuestra el teorema para cualquier predicado objetivo. `outcome_first` y `extend_first` demuestran las dos inclusiones del lema de primer paso. [`ATL.Model.satisfies_next_iff_cpre`](../../ATL/Semantics.lean) instancia el resultado con el conjunto de verdad de cualquier fórmula ATL, incluidas las fórmulas anidadas.

En un juego concurrente clásico, ¿qué tiene que decidir una coalición para garantizar que el siguiente estado pertenece a un conjunto $T$? Basta una jugada conjunta de sus miembros en el estado actual. La semántica de ATL, en cambio, cuantifica sobre estrategias definidas en todos los historiales. La igualdad de conjuntos del lema siguiente conecta ambas descripciones.

## Modelo y notación

Fijamos un CGS de Alur, Henzinger y Kupferman, un estado $s$, el conjunto de agentes $I$ y una coalición $A\subseteq I$. Para cada agente $a$ y estado $u$ hay acciones legales numeradas de $1$ a $d_a(u)$, con $d_a(u)\ge 1$. Un perfil conjunto legal $j$ en $u$ lleva al estado $\delta(u,j)$. Las elecciones son simultáneas. Usamos estrategias puras sobre historiales no vacíos de estados, con información perfecta y sin restricciones de equidad.

Una jugada $m$ de $A$ en $s$ fija una acción legal para cada miembro de $A$. Escribimos $D_A(s)$ para el conjunto de estas jugadas y $D(s)$ para el de perfiles conjuntos legales. Los sucesores compatibles son

$$
\operatorname{Succ}(s,m)=
\{\delta(s,j)\mid j\in D(s),\ j|_A=m\}.
$$

Una estrategia de coalición $F$ asigna a cada historial no vacío $h$ una jugada legal de $A$ en el último estado de $h$. Escribimos $\operatorname{Out}(s,F)$ para los caminos infinitos que empiezan en $s$ y en cada paso admiten un perfil conjunto legal que coincide con la jugada prescrita por $F$ en el prefijo recorrido.

## Lema del primer paso

Para toda estrategia $F$ de la coalición,

$$
\{\lambda(1)\mid\lambda\in\operatorname{Out}(s,F)\}
=\operatorname{Succ}(s,F([s])).
$$

**De camino a sucesor.** Si $\lambda$ es compatible con $F$, la condición de compatibilidad en el instante cero proporciona un perfil $j$ que extiende $F([s])$ y lleva a $\lambda(1)$.

**De sucesor a camino.** Sea $t\in\operatorname{Succ}(s,F([s]))$. Por definición existe un perfil legal $j_0$ compatible con $F([s])$ y con $\delta(s,j_0)=t$. Conservamos esa primera jugada. Partimos ahora del historial $[s,t]$. En cada paso posterior los miembros de $A$ juegan lo que prescribe $F$ para el historial construido y todos los demás agentes juegan su acción legal $1$. Aplicamos $\delta$, añadimos el nuevo estado al historial y repetimos por recursión sobre los naturales. Obtenemos un camino infinito compatible con $F$ cuyo primer sucesor es precisamente $t$. El argumento también vale cuando $t=s$: el historial del segundo turno sigue siendo $[s,s]$.

## Teorema

Sea $T$ cualquier conjunto de estados. Son equivalentes:

1. Existe una estrategia $F$ de $A$ tal que $\lambda(1)\in T$ para cada $\lambda\in\operatorname{Out}(s,F)$.
2. Existe $m\in D_A(s)$ tal que $\operatorname{Succ}(s,m)\subseteq T$.

**De 1 a 2.** Tomamos $m=F([s])$. Por el lema, cada sucesor compatible con $m$ aparece en el instante 1 de algún camino compatible con $F$. La hipótesis sitúa ese sucesor en $T$.

**De 2 a 1.** Construimos una estrategia total $F$ que en el historial $[s]$ juega $m$. En cualquier otro historial cada miembro de $A$ elige su acción legal $1$ en el estado actual. Entonces $F([s])=m$. El primer estado tras $s$ de cualquier camino compatible pertenece a $\operatorname{Succ}(s,m)$ y, por hipótesis, a $T$.

Tomando $T=\{t\mid M,t\models\varphi\}$ obtenemos la equivalencia entre la cláusula semántica de $M,s\models\langle\!\langle A\rangle\!\rangle X\varphi$ y la pertenencia de $s$ al predecesor controlable de $T$. La prueba sirve también cuando $\varphi$ contiene modalidades estratégicas anidadas: solo usa el conjunto de estados en que se satisface $\varphi$.

## Comprobaciones del alcance

- **Coalición vacía.** La única jugada es vacía y todos los perfiles conjuntos la extienden. El objetivo debe cumplirse en cada sucesor legal.
- **Coalición de todos los agentes.** Una jugada de la coalición ya es un perfil completo. Basta que alguno de esos perfiles lleve a $T$.
- **Necesidad de prolongación.** Fuera de la clase clásica, supóngase que la única transición desde $s$ lleva a un estado terminal $t$. Para $T=\varnothing$, si mantenemos la cuantificación exclusiva sobre caminos infinitos y existe la estrategia vacía de la coalición vacía, la condición 1 es vacuamente verdadera. La condición 2 es falsa porque $t$ es sucesor. En el modelo clásico, la disponibilidad permanente de una acción legal y la transición total excluyen este caso.
- **Hipótesis usadas.** La construcción utiliza la acción legal distinguida $1$ y la transición total, y conserva el historial entero al consultar $F$. La prueba no enumera el conjunto de estados. En una representación con acciones abstractas habría que proporcionar o justificar la selección de una acción legal por agente y estado.

## Correspondencia con el código

- La jugada parcial y sus sucesores son `CoalitionMove` y `moveOutcome` en [Basic.lean](../../ATL/Game/Basic.lean). La tabla de acciones numeradas de AHK se representa tomando como tipo de acciones los movimientos legales de cada agente y estado. El argumento funciona para cualquier familia de tipos de acciones no vacíos. Para rellenar jugadas no prescritas, la prueba genérica usa elección clásica.
- En [Next.lean](../../ATL/Game/Next.lean), una historia no vacía se descompone en la lista cronológica de estados anteriores y el estado actual. `Outcome` consulta la misma estrategia en cada prefijo. La extensión de una jugada inicial a estrategia usa esa jugada cada vez que se visita el estado inicial. Es una elección admisible porque el objetivo solo depende del instante 1.
- En Path1, revisión `38522f90`, `models_ax_iff_strategy` demuestra para fórmulas la equivalencia entre la cláusula local y la estratégica. La prueba usa `out_paths_first` y `out_paths_extend_first`. Hemos adaptado esa descomposición al predicado objetivo y a los tipos de historia y acción de este paquete. Path2 fija esa misma revisión de Path1 como dependencia. Este paquete se puede compilar con la distribución estándar de Lean. [Antecedente en Path1](https://github.com/david-arruga/ATL-LEAN/blob/38522f90a0b2c1115db61d56809e2e57ec133aeb/Lean/ATL.lean) · [Configuración de Path2](https://github.com/david-arruga/ATL-LEAN-PATH2/blob/ed057c33ceae1ad1638766a8caa6703e7c7efdc0/lakefile.toml)

## Referencias

- R. Alur, T. A. Henzinger y O. Kupferman, *Alternating-Time Temporal Logic*, JACM 49(5), 2002. §2.1 define el juego y las acciones. §3.2 define estrategias y caminos compatibles. La observación de localidad de X figura en la p. 686, justo antes del ejemplo 3.1. [Artículo](https://www.cis.upenn.edu/~alur/Jacm02.pdf)
- V. Goranko y G. van Drimmelen, *Complete axiomatization and decidability of Alternating-time temporal logic*, TCS 353, 2006. §2.3, definiciones 5–8. La definición 6 introduce los estados compatibles con una jugada y la definición 8 enuncia las dos caracterizaciones de X. [Artículo](https://doi.org/10.1016/j.tcs.2005.07.043)
