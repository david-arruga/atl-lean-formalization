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

## Comparison words

[RelationWire](../ATL/Encoding/RelationWire.lean) encodes one positive player count, one positive atom count and two positive pointed bodies. Between the bodies is a mask with one bit per player. Each body gives the number of states, an initial index and the listed rows. The comparison mode is supplied separately. Exact prefix reading implies unique full decoding. Neither a proper prefix nor a proper extension is a valid word.

[RelationLanguage](../ATL/Encoding/RelationLanguage.lean) returns none exactly off the valid instances. On valid words the Boolean is true exactly when one relation satisfies the requested indexed clauses, including the designated pair. [RelationTheory](../ATL/Encoding/RelationTheory.lean) connects the one-way answer to positive theory inclusion and the two-way answer to agreement on the restricted classical grammar. In both cases the only strategic coalition is the mask. Extensional normalization preserves rejection and both Boolean answers by validity reflection and truth preservation.

**Meter.** [The capped evaluator](../ATL/Encoding/RelationLimited.lean) rejects a parsed player count above K before enumeration. For B bits it charges at most

- B+1 field attempts, including failure,
- twice A for both validation and preparation on two systems,
- 2 B^(2K+4) matrix lookups for replies.

Here P = 2B+1+B(3B+2)+1 and A = B(B+1)B^K + 2B·B^K·P + 2(B+1)B·B^K. Validation builds full profiles and inspects proposals. [Preparation](../ATL/Encoding/RelationPreparation.lean) builds the two side lists once per state and evaluates all merged replies, charging their inspections again. [Erasure](../ATL/Encoding/RelationEvents.lean) proves that computing both systems and the matrix even on invalid intersections leaves the verdict unchanged. Label tests, old-cell retention, address computation, bit traversal, arithmetic, allocation and machine instructions do not enter this metric. AHKV98 fixes the player set. These event theorems alone cannot certify PTIME membership or hardness.
