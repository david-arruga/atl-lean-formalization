# Satisfiability and input size

The verified [decision procedure](../ATL/Satisfiability/Decision.lean) searches finite pointed CGSs and finite Hilbert refutations. Its termination proof uses the existence of evidence on one side. It supplies no numerical bound on the first successful search stage.

## The CTL lower-bound reduction

The source problem asks whether a CTL formula over finitely indexed atoms holds at a state of a finite serial Kripke graph. The target uses the same atom indices and exactly one player. Universal path quantification becomes the empty coalition and existential path quantification becomes the singleton. Each constructor translates directly, including nested until. To realize a serial graph as a finite CGS, the sole player proposes a state. A legal proposal reaches that state and every other proposal reaches a designated legal successor. In the reverse direction, forgetting the moves leaves a serial graph. [Reduction and equivalence](../ATL/Satisfiability/CTLReduction.lean)

For a fixed signature, the payload budget uses three bits per constructor and a common fixed width for atom indices, chosen large enough to name all atoms. CTL uses one bit per path quantifier. ATL uses one membership bit per player at each strategic modality. The translation preserves the payload budget exactly at one player. These counts omit signature headers. The formal theorem compares structural size measures. A binary parser, a machine-time bound for the reduction, and the EXPTIME-hardness of the source finite serial CTL problem remain separate obligations.

## Upper-bound targets

| Agent signature | Literature route | Outstanding formal work |
|---|---|---|
| A fixed finite set across all inputs | Van Drimmelen translates satisfiability to nonemptiness of alternating tree automata. Polynomial branching for this argument uses the fixed number of agents. | Connect the bounded-branching model theorem to the automaton, verify nonemptiness and account for its time on encoded inputs. |
| A supplied finite set that varies across inputs | Walther, Lutz, Wolter and Wooldridge distinguish three choices of model signature. Their type-elimination algorithm gives an exponential upper bound with an unbounded supply of agents. Their problem (a) supplies the model signature with the formula. | Relate their ATS semantics and encoding to the explicit-coalition CGS input. The [extended closure](../ATL/Satisfiability/TypeClosure.lean) is executable and has at most four distinct entries per syntax node. [Local types](../ATL/Satisfiability/LocalType.lean) implement T1–T4, include every semantic state label, and have a verified exponential counting bound. [One-step compatibility](../ATL/Satisfiability/SuccessorType.lean) is decidable for a supplied finite table with labelled successors. The voting construction from candidate types, eventuality fulfillment, elimination correctness and time bounds remain open. |

The parameter k in the Lean input fixes the agents of each individual model. A uniform complexity theorem must quantify over encoded signatures and account for their size. The paper's other conventions allow extra agents or require exactly those occurring in the formula. The supplied-signature reduction above makes no claim about those variants.

**Sources.** Van Drimmelen, [Satisfiability in Alternating-time Temporal Logic](https://lics.siglog.org/2003/vanDrimmelen-SatisfiabilityinAlt.html), LICS 2003. Walther, Lutz, Wolter and Wooldridge, [ATL Satisfiability is Indeed ExpTime-Complete](https://www.informatik.uni-leipzig.de/kr/research/papers/2006/WaLuWoWo-JLC06.pdf), §§1, 3–4, especially Definition 4.1 and Lemma 4.9.

The closure in Definition 4.1 operates on the original formula tree. A leading negation contributes its operand as its single negation, so inputs with successive negations keep their actual subformulas. A G or U contributes an X continuation for the same coalition. The [Goranko–van Drimmelen closure](../ATL/Completeness/Closure.lean) operates on normal forms, and their [extended closure](../ATL/Completeness/ExtendedClosure.lean) includes Boolean combinations modulo tautological equivalence. The linear bound proved for type elimination counts distinct formulas, independently of how much storage an unshared copy of each syntax tree occupies.
