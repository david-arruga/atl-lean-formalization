# ATL Lean Formalization

Biblioteca independiente de Lean 4 para la ATL de Alur, Henzinger y Kupferman. El paquete define la gramática de ATL y su relación de satisfacción sobre juegos concurrentes con valoración. La localidad de X está demostrada para cualquier fórmula, incluidas las que contienen modalidades estratégicas anidadas.

| Tema | Evidencia |
|---|---|
| Juegos, jugadas de coalición y sucesores compatibles | [Definiciones y pruebas Lean](ATL/Game/Basic.lean) |
| Estrategias, caminos compatibles y localidad de X | [Teorema Lean](ATL/Game/Next.lean) · [Enunciado y correspondencia con AHK §3.2](docs/semantica/localidad-de-X.md) |
| Fórmulas y satisfacción para átomos, ¬, ∨, X, G y U | [Gramática](ATL/Formula.lean) · [Cláusulas y primeros teoremas](ATL/Semantics.lean) · [AHK, §§3.1–3.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=14) |
| Ejemplo de dos estados | [Un interruptor controlado por un agente](ATL/Examples/Switch.lean) |
| Caracterizaciones de G y U | [Demostración en papel](docs/semantica/puntos-fijos-G-U.md) |
| Leyes de coalición y corrección deductiva | [Demostración en papel](docs/semantica/leyes-de-coaliciones.md) |

## Reproducir la verificación

Con Lean y Lake en la versión fijada por `lean-toolchain`, ejecutar desde la raíz:

```sh
lake build
lake env lean Audit.lean
lake env leanchecker ATL.Game.Basic ATL.Game.Next ATL.Formula ATL.Semantics ATL.Examples.Switch ATL
```

El paquete se importa con `import ATL`. `Audit.lean` muestra la signatura de la relación de satisfacción y las dependencias axiomáticas de los teoremas y del ejemplo.

[Estado y punto de reanudación](ESTADO.md)
