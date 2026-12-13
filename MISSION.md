# The ATL Formalization Project

The project aims to provide an open, reusable Lean library of established mathematics about classical alternating-time temporal logic. It is intended for readers who want to inspect a definition, check an assumption, reuse a theorem or reproduce a proof. English is the working language of the repository.

[Scope and conventions](SCOPE.md) · [Theorem catalogue](THEOREM_CATALOGUE.md) · [Bibliography](BIBLIOGRAPHY.md) · [Review status](PROGRESS.md)

## What counts as a result

A result needs an identifiable mathematical claim, a clear domain of quantification and a Lean declaration with checkable dependencies. For published claims, record the source and location. Explain any change in syntax, model class, input representation or strength. A different proof is welcome when it proves the same statement. Label repository refinements and consequences as such.

A successful build establishes that Lean accepted the declarations. Source comparison establishes whether those declarations express the intended mathematics. Coverage requires a continuing search for missing results, corrections and competing conventions. Keep the evidence for all three visible.

## Review practice

1. Trace the primary result and its dependencies. Check later corrections and counterexamples.
2. Write the target with its assumptions, including the cost model for an algorithmic claim. Record a case that would fail if an essential condition were removed.
3. Identify existing proofs and the precise missing implication. Record any proposed change to a shared representation in the [architecture notes](ARCHITECTURE.md).
4. When formal development is active, verify the implementation, replay the relevant declarations and inspect axiom dependencies. Preserve a documented connection to the reference semantics.
5. Update the catalogue, evidence and [resumption point](ESTADO.md). Report unfinished obligations even when the main construction works.

The long-term coverage goal includes semantics, deduction, models, expressiveness, decision procedures and computational complexity. Progress is measured against named results and their assumptions. A claim of comprehensive coverage requires a defensible account of the literature surveyed and the remaining gaps.
