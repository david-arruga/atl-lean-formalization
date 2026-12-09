# ATL Lean Formalization

Biblioteca independiente de Lean 4 para la ATL de Alur, Henzinger y Kupferman. El primer resultado verificado establece la equivalencia entre garantizar un objetivo en el siguiente estado mediante una estrategia sobre historias y garantizarlo con una sola jugada inicial. La formulación cuantifica sobre cualquier predicado de estados. La semántica inductiva sobre fórmulas completas sigue pendiente.

| Tema | Evidencia |
|---|---|
| Juegos, jugadas de coalición y sucesores compatibles | [Definiciones y pruebas Lean](ATL/Game/Basic.lean) |
| Estrategias, caminos compatibles y localidad de X | [Teorema Lean](ATL/Game/Next.lean) · [Enunciado y correspondencia con AHK §3.2](docs/semantica/localidad-de-X.md) |
| Caracterizaciones de G y U | [Demostración en papel](docs/semantica/puntos-fijos-G-U.md) |
| Leyes de coalición y corrección deductiva | [Demostración en papel](docs/semantica/leyes-de-coaliciones.md) |

## Reproducir la verificación

Con Lean y Lake en la versión fijada por `lean-toolchain`, ejecutar desde la raíz:

```sh
lake build
lake env lean Audit.lean
lake env leanchecker ATL.Game.Basic ATL.Game.Next
```

El paquete se importa con `import ATL`. La auditoría muestra la signatura de `ATL.Game.strategic_next_iff_cpre` y sus dependencias axiomáticas. En Lean 4.33.1 son `propext`, `Classical.choice` y `Quot.sound`.

[Estado y punto de reanudación](ESTADO.md)
