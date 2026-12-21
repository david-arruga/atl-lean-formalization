# Testing a specified coalition

[Catalogue](../THEOREM_CATALOGUE.md) · [Source comparison](model-representations.md#from-preservation-to-relation-testing) · [Verification](../PROGRESS.md)

## Deletion rounds

[AHKV98, pp. 7–9 and 16](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=7) compares two designated states for one coalition. Page 4 fixes the agent set for complexity. Page 9 counts strict removals of state pairs. The semantic bound below does not require finite action sets or a bound on the number of agents.

[Refinement.round](../ATL/Model/CoalitionRefinement.lean) starts with equal labels. Retain an old pair when every required source move has a target move whose every reply has a related source reply. In the reverse direction swap the games and transpose the same relation. The required families may differ. The empty backward family gives simulation. Two identical families give bisimulation. In particular a singleton family never silently acquires its complement.

Every closed relation survives every round. A stationary round is itself closed. [PairRefinement.rectangle](../ATL/Model/PairRefinement.lean) applies finite-layer stabilization to removed pairs indexed by positions in a covering list. Duplicate indices cost positions but do not invalidate coverage. Thus q·r rounds suffice for q and r states, including empty carriers. [CoalitionRounds](../ATL/Model/CoalitionRounds.lean) specializes the result to indexed proposals with actual complementary responses and recovers positive theory inclusion and restricted classical ATL agreement. All coalitions recover alternating bisimulation. The formulas use the project grammar. This is a bound on rounds alone.

## Materialized relation tests

[RelationBoard](../ATL/Encoding/RelationBoard.lean) takes two pointed lists of rows on a common positive signature, a coalition mask and a direction flag. Each player's menu is nonempty. The caller supplies neither a resolver nor a formula. The atom in the internal adapter does not enter the test. On either invalid input the solver returns none. Otherwise the Boolean at the two designated states characterizes the existence of a label-preserving relation satisfying the indexed proposal clauses for the mask. In two-way mode both clauses use the same relation.

[RelationProfiles](../ATL/Model/RelationProfiles.lean) splits profiles into actual choices and complementary replies, padding unused coordinates with legal defaults. Merging forgets this padding. Every legal choice has a representative and every represented reply is possible. [RelationDecision](../ATL/Model/RelationDecision.lean) proves correspondence with the semantic rounds at every depth. One rectangular vector stores the previous answers.

The exhaustive instrumented scan visits even removed pairs. At depth n it charges exactly n·d·m·m′ reply lookups, where d is one or two and m and m′ count complete profiles over all states with multiplicities. At q·r rounds this is at most 2B^(2k+4) for k players if B bounds both state counts and both total menu lengths. This only counts relation reads inside the move quantifiers. Setup, label comparison, retaining old values, loop control, data access and physical time require separate accounting.
