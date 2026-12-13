# From machine decisions to the two ATL hardness targets

[Earlier software inventory](mechanization-review.md#lean-complexity-libraries-inspected) · [Alternating-machine proofs](reduction-sources.md) · [Finite checks](fourth-review-checks.md)

**Update after synthesis.** The [working choice](machine-choice.md) uses a direct local argument. The circuit approach below remains an alternative.

**Fourth review.** Investigate the explicit one-tape machine and addressed circuits below as a shared proof route for both lower bounds. Use the independent P and EXPTIME definitions as comparison targets. Keep the existing alternating-machine arguments as literature references. The projects inspected use Lean 4.30.0 and the ATL repository pins 4.33.1. No dependency has been added. External declarations below were read at specific commits. They have not been rebuilt, audited for transitive assumptions or imported into ATL.

## What is actually defined?

All three projects use finite Boolean words. The machine representations and output conventions still require a formal comparison.

| Question | Upstream source | Consequence |
|---|---|---|
| Which P does classical-complexity use? | Its [dependency pin](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/concepts/lakefile.toml) and [alias](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/concepts/Lax434930/PolynomialTime.lean) resolve to [p-complement P](https://github.com/EdouardBonnet/p-complement/blob/289e82d4351fe8c710add0dcbffd0290f016994e/concepts/Lax554803/PolynomialTime.lean#L29). | There is a characteristic function on all words with a polynomial-time stack-machine implementation, identity input encoding and encoded Boolean output. |
| Is the single-tape characterization available? | Compare [SingleTapeP](https://github.com/EdouardBonnet/p-complement/blob/289e82d4351fe8c710add0dcbffd0290f016994e/concepts/Lax554803/MachineModels.lean#L45), the [statement file](https://github.com/EdouardBonnet/p-complement/blob/289e82d4351fe8c710add0dcbffd0290f016994e/concepts/Lax554803/ModelEquivalence.lean) and [singleTapeP_eq_P_closed](https://github.com/EdouardBonnet/p-complement/blob/289e82d4351fe8c710add0dcbffd0290f016994e/proofs/Lax554803Proofs/ModelEquivalence.lean#L24). | The concepts package declares the equality as an axiom. The proofs package separately gives a direct theorem via both inclusions. Select the closed theorem and check its actual axiom footprint before reuse. An import of the statement alone would be insufficient. |
| What does exponential time mean there? | [classical-complexity EXPTIME](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/concepts/Lax434930/ExponentialTime.lean#L24) | A single finite machine and polynomial are chosen before the input. The machine halts within $2^{p(n)}$ steps and answers by the terminal control state. |
| What does log space mean there? | [DSPACE](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/concepts/Lax434930/SpaceBounds.lean#L24) and [SpaceMachines](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/concepts/Lax434930/SpaceMachines.lean) | Read-only input and bounded work-head positions are available for decision. MC-007 additionally requires a write-only output stream and a correctness relation for the output word. |
| What does the circuit compiler take? | [GroupWL DecidesBy, InEXPTIME and PolynomialReduction](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/Complexity.lean#L67) | Deterministic two-way tape with finite control, a Boolean halting value, a bound $2^{c(n+1)^e}$, and a polynomial-time writer with output starting at the tape origin and terminated by a blank. |

**Required bridge.** A fixed finite single-tape transition which only writes or only moves can be encoded in one GroupWL tick by holding the head still or rewriting the same symbol. For the other direction, separate writing and moving using finitely many intermediate control states. Match the blank, bit injection, initial head position, tape orientation, final answer, and the extra tick needed to detect a terminal transition. Prove an execution invariant and a linear overhead bound including time zero. Polynomial bounds over natural coefficients are dominated by a constant times $(n+1)^e$. This also absorbs constant overheads in the exponent. These observations are a proof plan. The decision simulation alone does not transfer a word-valued transducer.

## A compact source already in Lean

In [AddressedCircuit](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/AddressedCircuit.lean#L64), a node is a gate type together with an r-bit address. A schema e lists a source type, a target type, a port, a product domain and an invertible Boolean map on each bit. For each admitted source address x it gives one wire into target address $f_e(x)$. Seeds and tests are lists of type and product-domain constraints. The [inductive truth predicate](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/AddressedCircuit.lean#L105) is the least closure of three rules.

- A seed is true.
- A scalar gate is true when some true predecessor enters through either port.
- An AND gate needs a true predecessor on each port. Each port can have several alternatives.

Acceptance means that some tested node is true. [Acyclicity](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/AddressedCircuit.lean#L117) gives a natural rank strictly increasing along each wire. The rank need never be printed.

The compiler for a fixed decider M with w work symbols and s active states uses r = 2d bits for time and tape position together. Its [certificates](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/MachineCircuit.lean#L164) give acyclicity, $n+d+2$ seed requests, $3+w$ test requests and $((3+w)(3+s))^3(2d^2+3d+2)$ schemas for an input word of length n. Gate types depend only on M. The [wiring cases](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/TableauWiring.lean#L17) describe binary carries, spatial offsets and local gate connections.

There is also a machine writer. [machineWord](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/CircuitDescription.lean#L171) serializes the compiled circuit. [compilerProgram_runs](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/MachinePrograms/CompilerAssembly.lean#L107) and [compilerMachine_computesBy](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/MachinePrograms/CompilerAssembly.lean#L125) supply a polynomial bound for producing that word in the exponential-time application. This removes a potential need to reconstruct the entire first stage. A polynomial-time **formula** writer, with matching input and output encodings, remains to be verified.

## SAT-011 via finite serial CTL

The following translation is a project construction. It applies to finite, acyclic, addressed circuits with the interface above. Set $d=c(n+1)^e+(n+1)+2$ as in [compile_decider](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/MachineCircuit.lean#L209). For any fixed exponential decider, acceptance of the resulting compact circuit is equivalent to membership of its input word. The formula below never enumerates its exponentially many addresses.

Use one type atom per gate type, r bits for the address and one incoming tag per schema. Valid requires exactly one type at every reachable state. A seed or test is the disjunction of its request predicates, checking type and coordinate constraints. The tag is bookkeeping for the proof edge by which a state was reached. It is not part of its circuit address. Write EX as ¬AX¬.

### Checking one predecessor

At a target state with address y, the unique possible source address for e is $x=f_e^{-1}(y)$. Each source bit $x_i$ is a literal over the current bit $y_i$, since a Boolean permutation either flips or preserves it. Write $L_i$ for that literal, $B_i$ for the child address atom when under AX, and $z_e$ for the tag. Define Pull(e) by conjoining

1. the correct target type and the source-domain test on the literals $L_i$,
2. $EX(z_e\land\mathrm{SourceType}_e)$, and
3. for every i, both implications
$$
(L_i\to AX(z_e\to B_i))\ \land\
(\neg L_i\to AX(z_e\to\neg B_i)).
$$

This forces the **same successor** to realize the whole source address. Separate existential witnesses for each bit would allow a target requiring 00 to use two different children 01 and 10. Only the tag is tested under the universal clauses for this edge. Other required edges can use different tagged children.

### Local rule and root

For a scalar type require Seed or the disjunction of Pull over all incoming schemas. For an AND type require the conjunction of the two port-specific disjunctions of Pull. An empty disjunction is false. Use ordinary Boolean implications from each type to its rule. The complete formula is

$$
\mathrm{Test}\ \land\ AG(\mathrm{Valid}\land\mathrm{Rules}).
$$

**Forward.** Choose a true test node and unfold a finite derivation of its inductive truth. Direct edges from conclusions to premises. Label each child with its incoming schema, duplicating a premise if different tags are needed. Give every seed leaf a self-loop to obtain seriality. A leaf already satisfies the scalar seed disjunct and has no obligations on its outgoing edge. The result is a finite model. The potentially large derivation is a witness, never part of the output.

**Backward.** Every reachable state denotes a unique typed address. Each satisfied Pull supplies a genuine incoming wire and a reachable predecessor state. Induct on the circuit rank to derive truth for each such state. A scalar uses its seed or one lower-ranked predecessor, and an AND uses one lower-ranked predecessor at each port. The root is tested, hence the circuit accepts. Acyclicity is essential. An unseeded scalar with a self-wire can otherwise support its own local rule indefinitely without an inductive proof.

**Writing cost.** The [canonical input](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/CircuitDescription.lean#L93) has unary counts and type codes, two domain bits per coordinate and one flip bit per coordinate. Index the distinct atom classes in disjoint intervals. Emit the pairwise type exclusions, request predicates and rules by repeated passes over this word. Each schema occurs in one relevant disjunction for its target type and port. Each Pull uses O(r+1) occurrences. For g types, h schemas and j requests this gives $O(1+g^2+(h+j)(r+1))$ tree nodes using binary conjunctions and disjunctions. The atom names have logarithmic width in the number of allocated atoms. A fixed number of nested scans and polynomial-size counters suffice. Generate prefix arities by counting the applicable entries before emitting each disjunction. This avoids shared-subtree assumptions. Constants use a designated atom. Compose with [the empty-coalition translation](reduction-sources.md#one-translation-for-four-signature-conventions) to obtain the desired ATL inputs.

One formal route would implement the second stage as a structured program on canonical words, prove its output and polynomial bound, then use [composeWords_runs](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/MachinePrograms/StructuredComposition.lean#L80) and the [stack-to-tape bounds](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/MachinePrograms/StackComplexity.lean#L43). The first stage always supplies canonical words, so the final map is total on all source words without requiring semantic acyclicity checks on arbitrary circuit strings. If claiming a separate reduction from a language of arbitrary circuit encodings, define its malformed and cyclic cases first.

## MC-007 via the same semantic compiler

For a deterministic polynomial-time decider choose a polynomial T dominating the run time, n and 1. Take the least d with $4T\le 2^d$. Now $d=O(\log(n+2))$ and $2^{2d}<64T^2$. Apply [accepts_iff_halt](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/MachineCircuit.lean#L164) directly to the actual answer, together with acyclicity. The exponential-time choice of address width would be unsuitable here.

Expand the addressed nodes explicitly. Make a fresh OR root selecting a test node. At each scalar node the OR player can move to a true sink if seeded, or follow any incoming wire backwards. At every AND node the AND player chooses a port. A fresh OR node for that port selects an incoming wire. If an OR position has no alternative, route it to a losing sink. The two sinks are absorbing, and only the winning sink has p. The fixed query is ⟨⟨{0}⟩⟩F p with the OR player numbered 0. Induction on circuit rank with the intervening port choice proves the value at each node, including an AND gate with a missing port. Test selection is existential.

**Uniformity still matters.** A logarithmic workspace transducer can enumerate type codes, addresses and port positions with counters, and rescan the schemas to count actions before writing a table row. For each outgoing choice of the game, invert the coordinate flips and check the domain. For seeds compare the position with n, rescan the input for that cell, and handle the head and blank conventions. The fixed machine has constant-size gate and transition tables. The wiring cases have indices bounded by d and test or flip address prefixes. All enumerated quantities are polynomial in n. Prove these claims against the actual code enumeration, including the empty word, numbering and header generation. The polynomial-time compiler theorem for the other choice of d supplies no log-space bound.

## Consequences for architecture

This route could replace the need to prove both alternating-space inclusions **inside the two hardness proofs**. The [CKS81-based derivations](reduction-sources.md) remain valuable independent comparisons. Neither route changes the upper bounds or the intended complexity classes. Before any dependency decision, verify the external declarations in a compatible build, audit transitive axioms and licensing, and fix one bit-language interface shared by the membership and hardness results. Keep model-specific code outside the semantic core.
