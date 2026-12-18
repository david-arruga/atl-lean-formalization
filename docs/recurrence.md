# Recurrence and persistence in original ATL

[LMO08 §4.2.2](https://arxiv.org/pdf/0804.2435#page=24) · [EXP-007](../THEOREM_CATALOGUE.md#equivalence-and-expressive-power) · [Checks](../PROGRESS.md#recurrence-and-persistence)

A path satisfies GF p when every position has a position at or after it where p holds. It satisfies FG p when p holds from some position onward. In both objectives the coalition chooses one strategy before quantifying over outcomes.

| Objective | Grand coalition (E) | Empty coalition (A) |
|---|---|---|
| GF p | EGF p is outside original ATL | AG AF p |
| FG p | EF EG p | AFG p is outside original ATL |

The two positive entries hold on arbitrary games. [Path splicing](../ATL/Expressiveness/RecurrencePolarity.lean) joins a prefix to a new continuation from its last state. This justifies the nested formulas for these extreme coalitions. The argument does not give the same rewrite for intermediate coalitions.

## Finite CTL obstruction

[The graph](../ATL/Expressiveness/RecurrenceGraph.lean) has levels 0 through n, each with a quiet state and a pulse. A quiet state may remain there, move to any lower quiet state or visit any lower pulse. At the top only, it may also visit its own pulse. Each pulse returns to the quiet state at the same level.

At the top, alternating quiet and pulse visits yields infinitely many pulses. Below the top each arrival at a pulse strictly decreases the level. Waiting can postpone a pulse arbitrarily, but no path there has infinitely many pulses. [The path proof](../ATL/Expressiveness/RecurrencePaths.lean) yields the dual assertion for eventual permanent quiet.

Why can a candidate formula fail to distinguish these levels? From a quiet state, every state reachable in finitely many steps is already an immediate successor. The quiet self-loop also gives a path that never moves. For arbitrary state predicates P and Q, this gives four exact reductions **at quiet states**.

| Temporal test | Equivalent test at a quiet state |
|---|---|
| EG P | P |
| AG P | AX P |
| A(P U Q) | Q |
| E(P U Q) | Q or (P and EX Q) |

At a pulse, unfolding once leads to its unique quiet successor. These facts give [structural agreement](../ATL/Expressiveness/RecurrenceAgreement.lean). If a subformula is constant for each label from level k onward, any two quiet states above k can match each successor by retaining its label and lowering its level to at most k. Lower states are matched identically. One extra level suffices at each modality. Applied to the one-player translation of a CTL formula, this proves agreement at two levels that disagree on EGF p and AFG ¬p.

## Indexed finite tables

[The encoding](../ATL/Expressiveness/RecurrenceTable.lean) uses one player and one atom. At each state the player may name any destination. An illegal destination returns the quiet state of the current level. That fallback is always legal, and every legal edge is realized. The two numbering maps transport paths in both directions.

For recurrence the atom marks pulses. For persistence it marks quiet states. Translating an indexed ATL formula to the pulse-labelled graph may introduce one extra negation per atomic occurrence. For a candidate with m syntax nodes, a common threshold of 2m therefore suffices. The two quiet states at levels 2m and 2m+1 agree on that candidate. There are exactly 4m+4 states in the table. This is a sufficient witness size, with no minimality claim.

[FiniteRecurrence](../ATL/Expressiveness/FiniteRecurrence.lean) rules out each proposed definition on the corresponding table. The construction depends on the candidate. It does not provide a fixed pair indistinguishable by all ATL formulas.

Run `lake build` and `lake env lean checks/Recurrence.lean`. The [regression](../checks/Recurrence.lean) inspects all sixteen transition entries at two levels, checks the opposite label conventions and exhibits a small pair that a next formula can distinguish below the agreement threshold.
