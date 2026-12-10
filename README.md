# ATL Lean Formalization

Biblioteca independiente de Lean 4 para la ATL de Alur, Henzinger y Kupferman. El paquete define la gramática de ATL y su relación de satisfacción sobre juegos concurrentes con valoración. Están demostradas la localidad de X, la caracterización de G por el mayor punto fijo y la de U fuerte por el menor punto fijo en los CGS finitos clásicos. Los operandos pueden contener modalidades estratégicas anidadas. Para una firma finita de agentes y un átomo base, Lean demuestra además que toda fórmula ATL sintácticamente consistente se satisface en la raíz de un modelo en árbol. Ese árbol se pliega en un CGS finito que satisface la misma fórmula. Para la firma clásica con al menos un agente y un átomo base, la validez sobre todos los CGS finitos equivale a la derivabilidad en el cálculo de Hilbert.

| Tema | Evidencia |
|---|---|
| CGS finito de AHK §2.1 | [Tabla de acciones, transición, valoración y conversión a modelo](ATL/Model/FiniteCGS.lean) |
| Juegos, jugadas de coalición y sucesores compatibles | [Definiciones y pruebas Lean](ATL/Game/Basic.lean) |
| Estrategias, caminos compatibles y localidad de X | [Teorema Lean](ATL/Game/Next.lean) · [Enunciado y correspondencia con AHK §3.2](docs/semantica/localidad-de-X.md) |
| Fórmulas y satisfacción para átomos, ¬, ∨, X, G y U | [Gramática](ATL/Formula.lean) · [Cláusulas y primeros teoremas](ATL/Semantics.lean) · [AHK, §§3.1–3.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=14) |
| Ejemplos y contraejemplos | [Interruptor de un agente](ATL/Examples/Switch.lean) · [Dos bits elegidos simultáneamente](ATL/Examples/MatchingBits.lean) |
| Caracterizaciones de G y U | [Mayor punto fijo de G](ATL/Game/Always.lean) · [Menor punto fijo de U, estrategia posicional y cota temporal](ATL/Model/FiniteUntil.lean) · [Pruebas en papel de G y U](docs/semantica/puntos-fijos-G-U.md) |
| Estrategias con memoria y posicionales | [Igualdad de los conjuntos de verdad para toda fórmula ATL en estados finitos](ATL/Model/Positional.lean) · [Ejemplo con X y G anidados](ATL/Examples/MatchingBits.lean) |
| Bisimulación alternante | [Definición por coaliciones e invariancia de toda fórmula ATL](ATL/Model/Bisimulation.lean) · [Dos implementaciones del interruptor](ATL/Examples/Switch.lean) |
| Caracterización de Hennessy–Milner | [Equivalencia lógica, bisimulación alternante y fórmulas separadoras con X](ATL/Model/HennessyMilner.lean) |
| Profundidad de una fórmula separadora | [Rondas de bisimulación y cota finita](ATL/Model/BisimulationDepth.lean) · [Familia con profundidad mínima exacta](ATL/Examples/Countdown.lean) |
| Leyes de coalición y estados alcanzables | [Leyes de un paso](ATL/Game/Coalition.lean) · [Modalidad universal y principios locales](ATL/Game/Reachability.lean) · [Relación con el cálculo deductivo](docs/semantica/leyes-de-coaliciones.md) |
| Cálculo de Goranko y van Drimmelen | [Esquemas y reglas](ATL/Deduction/Calculus.lean) · [Corrección sobre CGS finitos](ATL/Deduction/Soundness.lean) · [Diez leyes y reglas derivadas, proposición 28](ATL/Deduction/Derived.lean) |
| Primeros resultados para la completitud | [Consistencia sintáctica, reducción a existencia de modelos finitos y lema 31](ATL/Deduction/Consistency.lean) |
| Forma normal y clausuras | [Equivalencia derivable, proposición 30](ATL/Completeness/NormalForm.lean) · [Clausura mínima](ATL/Completeness/Closure.lean) · [Finitud de la clausura extendida](ATL/Completeness/ExtendedClosure.lean) |
| Etiquetas del modelo | [Cumplimiento de eventualidades y condiciones de sucesión de un nodo](ATL/Completeness/LocalConditions.lean) |
| Árbol consistente de un paso | [Existencia a partir de la etiqueta raíz, lema 33](ATL/Completeness/LocalTree.lean) · [Consistencia de las etiquetas hijas](ATL/Completeness/Successors.lean) · [Perfiles y grado de ramificación](ATL/Completeness/MoveTable.lean) |
| Etiquetas maximales y lema 35 | [Extensión consistente y finitud de Γ](ATL/Completeness/MaximalLabels.lean) · [Fórmula característica de cualquier subconjunto de Γ](ATL/Completeness/Characteristic.lean) |
| Realización en árboles finitos | [Estrategias, coestrategias y cuatro condiciones de realización, definición 34](ATL/Completeness/Realization.lean) · [Realización de U positivo y G negado y componentes del modelo, §§4.4–4.5](ATL/Completeness/Eventualities.lean) |
| Árbol final y completitud | [Ensamblaje por turnos](ATL/Completeness/FinalTree.lean) · [Realización en todo nodo, lemas 41–42](ATL/Completeness/GlobalRealization.lean) · [Interpretación como juego](ATL/Completeness/TreeModel.lean) · [Lema de verdad y existencia de modelo, lema 43 y teorema 44](ATL/Completeness/Truth.lean) |
| Propiedad de modelo finito y completitud finita | [Plegado del árbol por fase y componente](ATL/Completeness/FiniteComponents.lean) · [Conservación de la verdad bajo estrategias con memoria](ATL/Model/Transfer.lean) · [Teorema 46 y contramodelos finitos](ATL/Completeness/FiniteModel.lean) |

## El árbol de ramificación uniforme

El corolario 45 de Goranko y van Drimmelen fija la forma del árbol antes de elegir la valoración. En Lean, `n` es el número de agentes y `L = f.nodeCount` cuenta los nodos de la gramática original, incluida cada negación. La elección demostrada es `K = 4 * L * (1 + 2 * 2^n) + 1` acciones por agente. Cada nodo tiene exactamente `K^n` hijos distintos, uno por perfil conjunto. Para cada fórmula satisfacible de esa longitud existe una valoración de los nodos que la hace verdadera en la raíz. La cota es suficiente y la minimalidad queda abierta. [Árbol, cota y corolario 45](ATL/Completeness/Branching.lean) · [Conservación al duplicar acciones](ATL/Model/ActionCopies.lean)

## Cómo se representa un juego

Un jugador es un elemento `a : Agent`. Una coalición es un subconjunto de jugadores, representado por su condición de pertenencia `C : Agent → Prop`. En el estado `s`, el agente elige un elemento de `Action s a`. Una jugada de la coalición proporciona una elección para cada miembro. Un perfil completo proporciona una elección para cada agente y determina un único sucesor por `next`. La valoración `label s p` indica si la proposición atómica `p` es verdadera en `s`.

Para trabajar con la definición finita del artículo se usa `FiniteCGS k q p`, con `k` jugadores, `q` estados y `p` proposiciones. Sus campos exigen al menos un jugador y al menos una acción legal en cada par estado–jugador. `toModel` conserva la tabla de transición y la valoración, de modo que se pueden aplicar directamente la semántica y los teoremas del paquete. [Definición original, §2.1](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=6)

En un CGS finito con información perfecta, `S.toModel.satisfiesPositional_eq f` permite pasar entre dos lecturas de cualquier fórmula. En `Satisfies`, la coalición elige su movimiento a partir de la historia de estados. En `SatisfiesPositional`, lo elige a partir del estado actual. Cada operador estratégico elige su propia estrategia y considera todas las trayectorias compatibles con ella. Por ejemplo, en el juego de los dos bits la coalición de ambos jugadores puede producir una coincidencia en un paso. Desde el estado alcanzado, la coalición vacía ya puede garantizar que la coincidencia se mantiene para siempre, porque ese estado es absorbente. [Semántica posicional](ATL/Model/Positional.lean) · [AHK, p. 690](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=19)

Dos estados de juegos con los mismos agentes y átomos pueden ofrecer botones distintos y satisfacer las mismas fórmulas. Una bisimulación alternante exige que los átomos coincidan y que cada jugada de una coalición en el primer estado tenga una jugada correspondiente en el segundo. Cada sucesor permitido por esa segunda jugada debe poder emparejarse con un sucesor permitido por la primera. Se exige también la condición en sentido inverso. En el ejemplo del interruptor, guardar el valor anterior y añadir un botón redundante cuando está encendido conserva la verdad de toda fórmula sobre el átomo que indica si está encendido. [Definición y teorema](ATL/Model/Bisimulation.lean) · [Laroussinie, Markey y Oreiby, FoSSaCS 2007](https://www.irif.fr/~francoisl/PUBLIS/LMO-fossacs07.pdf#page=9)

Si cada estado de ambos juegos tiene finitos sucesores distintos, dos estados satisfacen las mismas fórmulas ATL exactamente cuando alguna bisimulación alternante los relaciona. Para distinguir cualquier par que incumpla esa condición bastan los átomos, la negación, la disyunción y X estratégico anidado. La fórmula separadora puede depender del par de juegos y estados. La prueba admite infinitos estados en total e infinitas acciones con efectos repetidos. Para un CGS con estados `Fin q`, la hipótesis se obtiene con `Game.imageFinite_fin`. [Teoremas y construcción de la fórmula](ATL/Model/HennessyMilner.lean)

En la ronda cero se comparan los átomos. En cada ronda posterior se comparan las jugadas de cada coalición en ambos sentidos, usando la ronda anterior para relacionar sus sucesores. Seguir relacionados en la ronda `d` equivale a coincidir en todas las fórmulas booleanas con X estratégico de profundidad a lo sumo `d`, si cada estado tiene finitos sucesores distintos. Para juegos de `q` y `r` estados bastan `q*r` rondas: cada ronda estricta descarta al menos un par. La cota se refiere al anidamiento de X. En la familia de cuenta atrás, un juego llega al átomo tras `k` pasos y el otro permanece en un estado donde el átomo es falso. La profundidad mínima de X que los distingue es exactamente `k`. [Prueba de la cota](ATL/Model/BisimulationDepth.lean) · [Cuenta atrás](ATL/Examples/Countdown.lean)

## Reproducir la verificación

Con Lean y Lake en la versión fijada por `lean-toolchain`, ejecutar desde la raíz:

```sh
lake build
lake env lean Audit.lean
lake env leanchecker ATL.Game.Basic ATL.Game.Next ATL.Formula ATL.Semantics ATL.Game.Always ATL.Game.Until ATL.Game.Coalition ATL.Game.Reachability ATL.Model.FiniteCGS ATL.Model.FiniteUntil ATL.Model.Positional ATL.Model.Bisimulation ATL.Model.HennessyMilner ATL.Model.BisimulationDepth ATL.Deduction.Calculus ATL.Deduction.Soundness ATL.Deduction.Derived ATL.Deduction.Consistency ATL.Completeness.NormalForm ATL.Completeness.Closure ATL.Completeness.ExtendedClosure ATL.Completeness.LocalConditions ATL.Completeness.LocalLabels ATL.Completeness.MoveTable ATL.Completeness.Successors ATL.Completeness.LocalTree ATL.Completeness.MaximalLabels ATL.Completeness.Characteristic ATL.Completeness.FiniteTree ATL.Completeness.Realization ATL.Completeness.RealizationTrees ATL.Completeness.LabelledSuccessors ATL.Completeness.Projection ATL.Completeness.Eventualities ATL.Completeness.FinalTree ATL.Completeness.InfinitePlay ATL.Completeness.UnfoldLabels ATL.Completeness.GlobalRealization ATL.Completeness.TreeModel ATL.Completeness.Truth ATL.Model.Transfer ATL.Completeness.FiniteComponents ATL.Completeness.FiniteModel ATL.Model.ActionCopies ATL.Completeness.Branching ATL.Examples.Switch ATL.Examples.MatchingBits ATL.Examples.Countdown ATL
```

El paquete se importa con `import ATL`. `Audit.lean` muestra la signatura de la relación de satisfacción y las dependencias axiomáticas de los teoremas y de los ejemplos.

[Estado y punto de reanudación](ESTADO.md)
