# Bibliography of classical ATL

Review synthesis, 13 December 2026. The [catalogue](THEOREM_CATALOGUE.md) uses the identifiers below. Numbering follows the linked text, which can differ between a preprint and the journal article. “Text” means the indicated passages were consulted. “Lead” records a bibliographic dependency or abstract for further review. A source may be evidence for one result and a lead for another.

## Foundations and semantics

### AHK97

R. Alur, T. A. Henzinger and O. Kupferman. *Alternating-Time Temporal Logic*. FOCS 1997, pp. 100–109. **Lead.** Conference citation. The full proceedings text remains to be checked. For the early ATS model use the explicitly related AHK98 report and the attribution in LMO08 §2.2. [Conference DOI](https://doi.org/10.1109/SFCS.1997.646098)

### AHK98

R. Alur, T. A. Henzinger and O. Kupferman. *Alternating-Time Temporal Logic*. University of California, Berkeley, ERL-98-20, 15 April 1998. **Text.** Abstract footnote, §§2.1, 3.1–3.2 and Thm. 5.1. Choice-set ATS semantics and model checking measured by joint transitions. Read with LMO08 §3 for the cost of the succinct input. A separate Penn report MS-CIS-98-09 also identifies the FOCS paper as an abbreviated version. [Berkeley report](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1998/ERL-98-20.pdf) · [Penn front matter](https://files01.core.ac.uk/download/pdf/76383799.pdf#page=1)

### AHK02

R. Alur, T. A. Henzinger and O. Kupferman. *Alternating-Time Temporal Logic*. Journal of the ACM 49(5), 672–713, 2002. **Text.** §§2.1, 3.1–3.2, Remark 3.4, Fig. 3, Prop. 5.1, Thms. 5.2 and 6.1. Baseline game, original grammar, strategic quantifiers, explicit model checking and the alternation-free comparison. [Article](https://doi.org/10.1145/585265.585270) · [Author PDF](https://www.cis.upenn.edu/~alur/Jacm02.pdf)

### AHKV98

R. Alur, T. A. Henzinger, O. Kupferman and M. Y. Vardi. *Alternating Refinement Relations*. CONCUR 1998. **Text.** Thms. 3, 6, 8 and 9. Alternating simulation and bisimulation on alternating transition systems (ATSs). The positive fragment in §5 restricts negation. Compare the fixed-coalition clauses on p. 16 with the two coalitions mentioned in Thm. 9. See the [row and column test](docs/model-representations.md#which-coalitions-must-be-matched). [Article](https://doi.org/10.1007/BFb0055622) · [Author PDF](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=16)

### GJ04

V. Goranko and W. Jamroga. *Comparing Semantics of Logics for Multi-agent Systems*. Synthese 139, 241–280, 2004. **Text.** Defs. 4–8, Thm. 5 as cited there, the fixed-point clauses after Def. 8, Prop. 16 and Example 10 on the incoming-profile construction, Prop. 18 and Thm. 19. Distinguish a local representation by a game from equality of sets of valid formulas. Apply the qualification in GJT13 when outcome sets may be infinite. [Author PDF](https://home.ipipan.waw.pl/w.jamroga/papers/comparing04KRA.pdf)

### P01

M. Pauly. *Logic for Social Software*. ILLC Dissertation Series 2001-10, University of Amsterdam, 2001. **Text.** Defs. 2.17, 2.23 and 2.25, Lemma 2.26 and Thm. 2.27. Outcome monotonicity is required at the level of the definition. The source calls the nonempty-game version strong playability. The claimed converse of Thm. 2.27 requires the qualification in GJT13. [Dissertation](https://eprints.illc.uva.nl/id/eprint/2029/1/DS-2001-10.text.pdf#page=40)

### P02

M. Pauly. *A Modal Logic for Coalitional Power in Games*. Journal of Logic and Computation 12(1), 149–166, 2002. **Lead with abstract confirmation.** For the detailed original argument this review used P01, the work cited as reference 16 in GJT13. The version of the representation claim used for comparison is stated in GJ04 Thm. 5 and reassessed in GJT13 §3. [Article](https://doi.org/10.1093/logcom/12.1.149)

### GJT13

V. Goranko, W. Jamroga and P. Turrini. *Strategic Games and Truly Playable Effectivity Functions*. Autonomous Agents and Multi-Agent Systems, 2013. **Text.** Defs. 3 and 8–9, Props. 1–2 and 4–6, Thm. 1 and Remark 2 in the author manuscript. Corrects the scope of the representation theorem. Remark 2 outlines why the ATL validities can still coincide. [Article](https://doi.org/10.1007/s10458-012-9192-y) · [Author PDF](https://home.ipipan.waw.pl/w.jamroga/papers/trulyplayable12jaamas.pdf)

### GKR18

V. Goranko, A. Kuusisto and R. Rönnholm. *Game-Theoretic Semantics for Alternating-Time Temporal Logic*. ACM Transactions on Computational Logic, 2018. **Text.** Numbering from arXiv v3 (2019), Defs. 2.1–2.3 and 4.16, [Example 3.11](https://arxiv.org/pdf/1602.07667#page=12), Thms. 4.29, 5.1 and 5.6, Prop. 5.7. Positional object-level strategies, primitive R and derived G. Compare finite time limits with ordinary truth on image-finite games. [Article](https://doi.org/10.1145/3179998) · [Versioned text](https://arxiv.org/pdf/1602.07667v3)

## Proof theory, satisfiability and fragments

### VD03

G. van Drimmelen. *Satisfiability in Alternating-time Temporal Logic*. LICS 2003, 208–217. **Lead with abstract confirmation.** Automata approach. Use GvD06 §5 and WLWW06 Thm. 1.1 for the fixed-player qualification. [Proceedings record](https://lics.siglog.org/2003/vanDrimmelen-SatisfiabilityinAlt.html)

### GvD06

V. Goranko and G. van Drimmelen. *Complete axiomatization and decidability of Alternating-time temporal logic*. Theoretical Computer Science 353, 93–117, 2006. **Text.** Def. 1, Remark 2, Defs. 11–12, Prop. 13, Lemmas 17–18, Def. 19, Remark 20, Def. 27, Props. 28–30, the construction through Thm. 46, and §5, particularly Def. 48, Prop. 49, Thms. 50–52 and Remark 53. Source of the calculus, model existence argument and fixed-player automata target. [Article](https://doi.org/10.1016/j.tcs.2005.07.043) · [Consulted text](https://www.researchgate.net/publication/220153965_Complete_axiomatization_and_decidability_of_Alternating-time_temporal_logic)

### MS95

D. E. Muller and P. E. Schupp. *Simulating alternating tree automata by nondeterministic automata. New results and new proofs of the theorems of Rabin, McNaughton and Safra*. Theoretical Computer Science 141, 69–107, 1995. **Text.** §1, Thm. 1.2. Simulation and the Büchi acceptance clause cited by GvD06. The [pair construction](docs/satisfiability-upper-bounds.md#accounting-for-the-alphabet-and-nonemptiness) gives an independent [indexed bound](docs/atl26-02.md#why-the-bound-holds) for the ATL machines. [Article](https://doi.org/10.1016/0304-3975(94)00214-4) · [Text](https://www.sciencedirect.com/science/article/pii/0304397594002144/pdf)

### WLWW06

D. Walther, C. Lutz, F. Wolter and M. Wooldridge. *ATL Satisfiability is Indeed ExpTime-complete*. Journal of Logic and Computation 16(6), 765–787, 2006. **Text.** Thm. 1.1, Def. 2.2, §2 branching example, Thm. 3.1, Lemma 3.2, Defs. 4.1–4.6, Lemmas 4.7–4.10. Supplied, arbitrary and formula-defined signatures are distinct input conventions. See the [seriality check](ARCHITECTURE.md#modal-reduction) before adapting Lemma 4.10. [Article](https://doi.org/10.1093/logcom/exl009) · [Journal PDF](https://www.cs.ox.ac.uk/people/michael.wooldridge/pubs/jlc2006.pdf) · [Author version](https://www.informatik.uni-leipzig.de/kr/research/papers/2006/WaLuWoWo-JLC06.pdf)

### GS09

V. Goranko and D. Shkatov. *Tableau-based decision procedures for logics of strategic ability in multiagent systems*. ACM Transactions on Computational Logic, 2009. **Text.** Catalogue numbering follows arXiv:0803.2306, especially §2.4, Defs. 2.26–2.32 and Thms. 2.24, 2.33, 3.5, 3.9, 5.15, 5.37 and 6.4, and Remark 2.34. The arXiv positional completeness result 5.37 appears as 5.39 in the journal text. [Article](https://doi.org/10.1145/1614431.1614434) · [Numbered text](https://arxiv.org/pdf/0803.2306) · [Journal text](https://www.academia.edu/19269796/Tableau_based_decision_procedures_for_logics_of_strategic_ability_in_multiagent_systems)

### GV14

V. Goranko and S. Vester. *Optimal Decision Procedures for Satisfiability in Fragments of Alternating-time Temporal Logics*. Advances in Modal Logic 10, 2014. **Text.** §§2–3, Prop. 5.4 and Thm. 5.7(iv). Tight satisfiability, flat strategic syntax with release. The hardness instances use only strategic X. [Binary bounds](docs/atl27-06.md) cover flat X, flat original ATL and the X,U,R grammar with separate decoding. [The typed construction](docs/atl27-05.md#sat-026-on-tight-flat-x) verifies the semantic equivalence with a positive inner signature. [Proceedings](https://www.aiml.net/volumes/volume10/Goranko-Vester.pdf) · [Author PDF](https://www2.philosophy.su.se/goranko/papers/AiML2014-Optimal%20decision%20procedures%20for%20satisfiability%20in%20fragments%20of%20alternating-time%20temporal%20logics.pdf)

### RS19

M. Rybakov and D. Shkatov. *Complexity and Expressivity of Branching- and Alternating-Time Temporal Logics with Finitely Many Variables*. arXiv:1810.09142v2, 2019. **Text.** §3, Thms. 3.10–3.11, Remark 4.1 and Thms. 5.2, 5.6. Uses fixed agents, primitive falsity and a single propositional variable. The embedding claim is equisatisfiability. The project’s [one-letter construction](docs/atl27-06.md#one-letter-serial-markers) uses the smaller serial AX/AG source, with a different marker graph. On p. 14 the displayed ATL until clause repeats an unsubscripted operand. Read it against the indexed path clause on the same page and AHK02 §3.2. [Versioned preprint](https://arxiv.org/abs/1810.09142v2) · [PDF](https://arxiv.org/pdf/1810.09142#page=14)

### RS22

M. Rybakov and D. Shkatov. *Complexity of finite-variable fragments of propositional temporal and modal logics of computation*. Theoretical Computer Science, 2022. **Lead with abstract confirmation.** The journal abstract confirms the one-variable ATL complexity result. Keep the stronger preprint embedding claim separately attributed until its detailed proof has been checked. [Article](https://www.sciencedirect.com/science/article/abs/pii/S0304397522002845) · [Abstract](https://publications.hse.ru/en/articles/619245943)

## Model representation, expressiveness and complexity dependencies

### LMO08

F. Laroussinie, N. Markey and G. Oreiby. *On the Expressiveness and Complexity of ATL*. Logical Methods in Computer Science 4(2:7), 2008. **Text.** Defs. 2.2–2.3, §3.1–3.3, Def. 4.1, Thm. 4.2 (including the construction on pp. 19–20), Thm. 4.3, Lemmas 4.4–4.5, Remarks 4.6–4.7. Their ATLorig denotes the AHK fragment. Their fuller ATL syntax includes strategic release. [Input conventions and translation costs](docs/atl26-02.md) compare Proposition 3.2 and Theorem 4.2(1,2,5,6) with typed Lean statements. [Size bounds](docs/atl26-03.md) state the pricing conventions for Theorem 4.2. [ATS predecessor comparisons](docs/ats-predecessors.md) cover Definition 2.3 and Proposition 3.8, including Algorithm 2 in Section 3.3. [Binary reductions and oracle evaluation](docs/atl27-01.md) cover the sequential construction of Proposition 3.10, Lemma 3.11 and Theorem 3.12 with explicit remaining machine obligations. [Adaptive machines](docs/atl27-02.md) formalize the oracle-class comparison in Section 3.3 independently and identify the remaining ATS implementation and syntax conditions. [The physical proofs and grammar comparison](docs/atl27-04.md) discharge the ATS obligations for the specified binary inputs. [Ordered guards on binary words](docs/atl27-05.md) cover Proposition 3.3 and Theorem 3.7 with separate proofs of physical verification and adaptive hardness. [Journal](https://lmcs.episciences.org/826) · [PDF](https://arxiv.org/pdf/0804.2435)

### I81

N. Immerman. *Number of Quantifiers Is Better Than Number of Tape Cells*. Journal of Computer and System Sciences 22, 384–406, 1981. **Text.** §5, p. 393, Prop. 6. Alternating graph accessibility (AGAP) on acyclic graphs is complete for P under log-space reductions. The text sketches hardness. The printed AND clause requires at least one outgoing edge. [Author PDF](https://people.cs.umass.edu/~immerman/pub/quantifiers.pdf#page=10)

### CKS81

A. K. Chandra, D. C. Kozen and L. J. Stockmeyer. *Alternation*. Journal of the ACM 28(1), 114–133, 1981. **Text.** Thms. 2.5–2.6, Thms. 3.3–3.4 and Cor. 3.5–3.6. For constructible space bounds at least logarithmic, the halting normalization bounds every branch. Alternating logarithmic and polynomial space supply the two source classes. The [direct proof plan](docs/machine-choice.md#one-local-computation-lemma) adapts the backward cell test of Thm. 3.4. Annotating a scanned cell with the control reduces the four-symbol neighborhood there to three cells here. [Article](https://doi.org/10.1145/322234.322243) · [Text](https://people.cs.umass.edu/~immerman/cs601/alternation.pdf#page=8)

### GHR95

R. Greenlaw, H. J. Hoover and W. L. Ruzzo. *Limits to Parallel Computation. P-Completeness Theory*. Oxford University Press, 1995. **Text.** §§6.1–6.2, Thm. 6.2.2 and Appendix A.2.3. Circuit-value route and a universal successor clause without the explicit nonemptiness condition of I81. The book’s circuit reduction convention should be distinguished from the project’s log-space transducer obligation. [Publisher](https://academic.oup.com/book/41695) · [Author PDF](https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf#page=145)

### EH85

E. A. Emerson and J. Y. Halpern. *Decision Procedures and Expressiveness in the Temporal Logic of Branching Time*. Journal of Computer and System Sciences 30, 1985. **Text.** Thm. 4.1, Thm. 5.1 and Remark 5.2. Finite models and a deterministic exponential upper bound for CTL. The lower-bound remark refers back to the dynamic logic proof. [Article](https://www.sciencedirect.com/science/article/pii/0022000085900017) · [Author PDF](https://www.cs.cornell.edu/home/halpern/papers/ctl.pdf)

### MMTV08

A. Meier, M. Mundhenk, M. Thomas and H. Vollmer. *The Complexity of Satisfiability for Fragments of CTL and CTL⋆*. Electronic Notes in Theoretical Computer Science 223, 201–213, 2008. **Text.** §2 and Thm. 3.2(iii), pp. 208–209. The models are finite with a total successor relation. The pair {AX, AG} with full Booleans belongs to the EXPTIME-complete cases. See M11 for the proof details. [Article](https://doi.org/10.1016/j.entcs.2008.12.040) · [Text](https://d-nb.info/121381054X/34#page=8)

### M11

A. Meier. *On the Complexity of Modal Logic Variants and their Fragments*. Dissertation, Leibniz Universität Hannover, 2011. **Text.** Lemma 3.7, especially the {AX, AG} construction. Alternating polynomial-space configurations, local successor obligations and EX by Boolean duality. The [proposed adaptation](docs/reduction-sources.md#configuration-formula) makes branch termination and the extraction of an accepting tree explicit. [University PDF](https://www.thi.uni-hannover.de/fileadmin/thi/abschlussarbeiten/meier-diss.pdf#page=56)

### FL79

M. J. Fischer and R. E. Ladner. *Propositional Dynamic Logic of Regular Programs*. Journal of Computer and System Sciences 18, 194–211, 1979. **Lead.** EH85 Remark 5.2 points to the adaptation of this argument. Extract or replace the hardness proof for the precise serial CTL language used in Lean. [Article](https://www.sciencedirect.com/science/article/pii/0022000079900461)

### SEP

*Modal Logic*, Stanford Encyclopedia of Philosophy. **Convention check.** The frame condition for D is seriality. The basic K frame convention permits dead ends. This distinction matters in the translation of global consequence. [Entry](https://plato.stanford.edu/entries/logic-modal/)

## Previous mechanization

### ZLS12

D. Zanarini, C. Luna and L. Sierra. *Alternating-time Temporal Logic in the Calculus of (Co)Inductive Constructions*. SBMF 2012. **Text.** Def. 4 and §§3–4, Thm. 1 and Lemma 1. The Coq account uses inductive and coinductive temporal predicates. Compare their proof of the validity of the schemes with the path semantics and fixed-point characterizations in Lean. A formal proof of validity of schemes alone gives no completeness theorem. [Author PDF](https://fceia.unr.edu.ar/~dante/archivos/sbmf12.pdf)

### LSZ14

C. Luna, L. Sierra and D. Zanarini. *Formalizing Alternating-time Temporal Logic in the Coq Proof Assistant*. Technical report RT 14-13, 2014. **Text.** §§3.2–3.3, Defs. 5–7, Thm. 1, Lemma 2 and reference 27. See the [comparison and tests](docs/mechanization-review.md) for action legality, membership types, overlapping coalitions and separate strategy witnesses. [Report](https://www.colibri.udelar.edu.uy/jspui/bitstream/20.500.12008/5822/1/TR1413.pdf)

### Z10

D. Zanarini. *Formalization of alternating time temporal logic in Coq*, 2010, as cited in ZLS12 reference 23 and LSZ14 reference 27. **Lead.** The author's index links an archive. Its revision and proof contents are unverified. A separate GitHub repository citing the 2012 paper is discussed in the [code review](docs/mechanization-review.md#coq-provenance). [Author index](https://www.fceia.unr.edu.ar/~dante/in.html)

## Search record

The first pass followed the semantics, proof theory and decision arguments of AHK02, GvD06, WLWW06 and LMO08 in both directions. The incoming dependencies include AGAP, finite CTL satisfiability and game representation. Forward searches targeted corrections to playability, model translations, tableau methods, restricted signatures, flat fragments and prior mechanization. The primary-text notes describe the passages checked. A later pass should record proof dependencies for each lead, alternative proofs and newer work, including any errata. The corpus remains open.

The second pass compared I81 to GHR95 and followed both lower bounds back to CKS81. Searching for finite total CTL models with a restricted temporal vocabulary led to MMTV08 and M11. The [reduction notes](docs/reduction-sources.md) separate these sources from the project's adaptations. A parallel reading of GvD06, GS09 and GKR18 identified [two co-move conventions](docs/co-strategies.md) and the precise role of image-finiteness. No new proof status follows from a bibliographic match.

The third pass checked the early technical report, representation changes, fixed-coalition quantifiers and the operators used in hardness instances. It compared LSZ14 with ZLS12 and followed their shared code citation. The [software inventory](docs/mechanization-review.md#lean-complexity-libraries-inspected) pins four external Lean snapshots for source inspection. Software snapshots and repository diagnostics are tracked separately from the publication counts. The [fragment notes](docs/fragment-reductions.md) identify original project adaptations separately from the published arguments.

The fourth pass traced the representation correction to P01 and checked the abstract temporal semantics against the [calculus](docs/effectivity.md). It separated the [two upper-bound proofs](docs/satisfiability-upper-bounds.md) and followed the alternating automata citation to MS95. The [machine comparison](docs/machine-reductions.md) records the exact P dependency and the circuit compiler declarations consulted. Direct retrieval of the AHK97 proceedings text and the Z10 archive remained unsuccessful.
