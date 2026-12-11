import ATL.Satisfiability.Certificate
import ATL.Satisfiability.Search

namespace ATL.CertificateSearch

private def applyAll (fs : List (α → β)) (xs : List α) : List β :=
  fs.flatMap fun f => xs.map f

private theorem mem_applyAll {fs : List (α → β)} {xs : List α}
    (hf : f ∈ fs) (hx : x ∈ xs) : f x ∈ applyAll fs xs :=
  List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨x,hx,rfl⟩⟩

private def formulas (k p : Nat) : Nat → List (InputFormula k p)
  | 0 => []
  | n+1 =>
    let fs := formulas k p n
    let cs := CandidateSearch.coalitionVectors k n
    ((List.finRange p).map InputFormula.atom) ++
      (fs.map InputFormula.neg) ++
      (applyAll (fs.map InputFormula.disj) fs) ++
      (applyAll (cs.map InputFormula.next) fs) ++
      (applyAll (cs.map InputFormula.always) fs) ++
      (applyAll (applyAll (cs.map InputFormula.until) fs) fs)

private theorem formulas_cover (x : InputFormula k p) :
    ∃ b, ∀ n, b ≤ n → x ∈ formulas k p n := by
  induction x with
  | atom x0 =>
    refine ⟨0+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [formulas, List.mem_append, or_assoc]
      left; exact (List.mem_map.mpr ⟨x0, (List.mem_finRange x0), rfl⟩)
  | neg x0 ih0 =>
    obtain ⟨b0, h0⟩ := ih0
    refine ⟨(max 0 b0)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [formulas, List.mem_append, or_assoc]
      right; left; exact (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩)
  | disj x0 x1 ih0 ih1 =>
    obtain ⟨b0, h0⟩ := ih0
    obtain ⟨b1, h1⟩ := ih1
    refine ⟨(max (max 0 b0) b1)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [formulas, List.mem_append, or_assoc]
      right; right; left; exact (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega)))
  | next x0 x1 ih1 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    obtain ⟨b1, h1⟩ := ih1
    refine ⟨(max (max 0 b0) b1)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [formulas, List.mem_append, or_assoc]
      right; right; right; left; exact (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega)))
  | always x0 x1 ih1 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    obtain ⟨b1, h1⟩ := ih1
    refine ⟨(max (max 0 b0) b1)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [formulas, List.mem_append, or_assoc]
      right; right; right; right; left; exact (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega)))
  | «until» x0 x1 x2 ih1 ih2 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    obtain ⟨b1, h1⟩ := ih1
    obtain ⟨b2, h2⟩ := ih2
    refine ⟨(max (max (max 0 b0) b1) b2)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [formulas, List.mem_append, or_assoc]
      right; right; right; right; right; exact (mem_applyAll (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega))) (h2 n (by omega)))

private def trees (k p : Nat) : Nat → List (Certificate k p)
  | 0 => []
  | n+1 =>
    let fs := formulas k p n
    let cs := CandidateSearch.coalitionVectors k n
    let ts := trees k p n
    (fs.map Certificate.taut) ++
      (cs.map Certificate.bottom) ++
      (cs.map Certificate.top) ++
      (fs.map Certificate.grand) ++
      (applyAll (applyAll (applyAll (cs.map Certificate.superadd) cs) fs) fs) ++
      (applyAll (cs.map Certificate.fpAlways) fs) ++
      (applyAll (applyAll (cs.map Certificate.gfp) fs) fs) ++
      (applyAll (applyAll (cs.map Certificate.fpUntil) fs) fs) ++
      (applyAll (applyAll (applyAll (cs.map Certificate.lfp) fs) fs) fs) ++
      (applyAll (applyAll (applyAll (fs.map Certificate.mp) fs) ts) ts) ++
      (applyAll (applyAll (applyAll (cs.map Certificate.nextMono) fs) fs) ts) ++
      (ts.map Certificate.necessitate)

private theorem trees_cover (x : Certificate k p) :
    ∃ b, ∀ n, b ≤ n → x ∈ trees k p n := by
  induction x with
  | taut x0 =>
    obtain ⟨b0, h0⟩ := formulas_cover x0
    refine ⟨(max 0 b0)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      left; exact (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩)
  | bottom x0 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    refine ⟨(max 0 b0)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; left; exact (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩)
  | top x0 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    refine ⟨(max 0 b0)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; right; left; exact (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩)
  | grand x0 =>
    obtain ⟨b0, h0⟩ := formulas_cover x0
    refine ⟨(max 0 b0)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; right; right; left; exact (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩)
  | superadd x0 x1 x2 x3 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    obtain ⟨b1, h1⟩ := CandidateSearch.coalitionVectors_cover x1
    obtain ⟨b2, h2⟩ := formulas_cover x2
    obtain ⟨b3, h3⟩ := formulas_cover x3
    refine ⟨(max (max (max (max 0 b0) b1) b2) b3)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; right; right; right; left; exact (mem_applyAll (mem_applyAll (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega))) (h2 n (by omega))) (h3 n (by omega)))
  | fpAlways x0 x1 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    obtain ⟨b1, h1⟩ := formulas_cover x1
    refine ⟨(max (max 0 b0) b1)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; right; right; right; right; left; exact (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega)))
  | gfp x0 x1 x2 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    obtain ⟨b1, h1⟩ := formulas_cover x1
    obtain ⟨b2, h2⟩ := formulas_cover x2
    refine ⟨(max (max (max 0 b0) b1) b2)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; right; right; right; right; right; left; exact (mem_applyAll (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega))) (h2 n (by omega)))
  | fpUntil x0 x1 x2 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    obtain ⟨b1, h1⟩ := formulas_cover x1
    obtain ⟨b2, h2⟩ := formulas_cover x2
    refine ⟨(max (max (max 0 b0) b1) b2)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; right; right; right; right; right; right; left; exact (mem_applyAll (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega))) (h2 n (by omega)))
  | lfp x0 x1 x2 x3 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    obtain ⟨b1, h1⟩ := formulas_cover x1
    obtain ⟨b2, h2⟩ := formulas_cover x2
    obtain ⟨b3, h3⟩ := formulas_cover x3
    refine ⟨(max (max (max (max 0 b0) b1) b2) b3)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; right; right; right; right; right; right; right; left; exact (mem_applyAll (mem_applyAll (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega))) (h2 n (by omega))) (h3 n (by omega)))
  | mp x0 x1 x2 x3 ih2 ih3 =>
    obtain ⟨b0, h0⟩ := formulas_cover x0
    obtain ⟨b1, h1⟩ := formulas_cover x1
    obtain ⟨b2, h2⟩ := ih2
    obtain ⟨b3, h3⟩ := ih3
    refine ⟨(max (max (max (max 0 b0) b1) b2) b3)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; right; right; right; right; right; right; right; right; left; exact (mem_applyAll (mem_applyAll (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega))) (h2 n (by omega))) (h3 n (by omega)))
  | nextMono x0 x1 x2 x3 ih3 =>
    obtain ⟨b0, h0⟩ := CandidateSearch.coalitionVectors_cover x0
    obtain ⟨b1, h1⟩ := formulas_cover x1
    obtain ⟨b2, h2⟩ := formulas_cover x2
    obtain ⟨b3, h3⟩ := ih3
    refine ⟨(max (max (max (max 0 b0) b1) b2) b3)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; right; right; right; right; right; right; right; right; right; left; exact (mem_applyAll (mem_applyAll (mem_applyAll (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩) (h1 n (by omega))) (h2 n (by omega))) (h3 n (by omega)))
  | necessitate x0 ih0 =>
    obtain ⟨b0, h0⟩ := ih0
    refine ⟨(max 0 b0)+1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [trees, List.mem_append, or_assoc]
      right; right; right; right; right; right; right; right; right; right; right; exact (List.mem_map.mpr ⟨x0, (h0 n (by omega)), rfl⟩)


/-- Inspect one finite collection of proof trees for a refutation. -/
def search (base : Fin p) (f : InputFormula k p) (n : Nat) : Option (Certificate k p) :=
  (trees k p n).find? fun c => c.proves base (.neg f)

theorem search_sound {base : Fin p} {f : InputFormula k p} {n} {c : Certificate k p}
    (found : search base f n = some c) : c.proves base (.neg f) = true := by
  unfold search at found
  have accepted := List.find?_some found
  exact accepted

theorem search_complete (players : 0 < k) (base : Fin p) (f : InputFormula k p)
    (unsat : ¬ FiniteSatisfiable f.decode) :
    ∃ b, ∀ n, b ≤ n → (search base f n).isSome = true := by
  obtain ⟨c,hc⟩ := (Certificate.unsatisfiable_iff_refutation players base f).mp unsat
  obtain ⟨b,hb⟩ := trees_cover c
  refine ⟨b, fun n hn => ?_⟩
  cases eq : search base f n with
  | some => rfl
  | none => exact False.elim ((List.find?_eq_none.mp eq c (hb n hn)) hc)

end ATL.CertificateSearch
