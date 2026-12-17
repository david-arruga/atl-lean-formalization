import ATL.Complexity.SATRetain

/-! A site is a marked occurrence with a known tree. At a non-leaf
the next mark is exactly the first child, beyond every mask bit. -/
namespace ATL.Complexity.SATSite
open Encoding Instructions SATIndex SATIntervals SATVirtual OpPositions

variable (x : FormulaInput)
local notation "F" => InputFormula x.players x.atoms
local notation "w" => encodeFormula x

def Mark (i : Nat) := (BitTrack.read (result x i)).1 = true
def At (i : Nat) (f : F) := Mark x i ∧ ∃ r, (w).drop i = putTree f r
def Gap (i j : Nat) := i < j ∧ Mark x j ∧ ∀ l, i < l → l < j → ¬ Mark x l

variable {x} {i j : Nat} {f : InputFormula x.players x.atoms}

theorem atMark (m : Mark x i) : ∃ f, At x i f := by
  obtain ⟨f,_,a,_⟩ := SATIntervals.marked x i m
  obtain ⟨⟨g,r⟩,e,_⟩ := Option.map_eq_some_iff.mp a
  exact ⟨g,m,r,(readTree_iff ..).mp e⟩

theorem At.word (h : At x i f) : source x i = payload f := by
  obtain ⟨r,e⟩ := h.2
  have a : inspect x.players x.atoms (encodeFormula x) i = some f := by
    rw [inspect,e,readTree_putTree]; rfl
  exact (exact_slice a).2.2.2

theorem At.bounds (h : At x i f) :
    i+3 ≤ SATLocate.endpoint x i ∧ SATLocate.endpoint x i ≤ (encodeFormula x).length := by
  obtain ⟨r,e⟩ := h.2
  have a : inspect x.players x.atoms (encodeFormula x) i = some f := by
    rw [inspect,e,readTree_putTree]; rfl
  obtain ⟨_,cap,len,_⟩ := exact_slice a
  have low : 3 ≤ (payload f).length := by cases f <;> simp [payload,putTree] <;> omega
  exact ⟨by unfold SATLocate.endpoint; omega,cap⟩

private theorem adjacent {k p : Nat} (os : List (Op k p)) (u : Word) (i : Nat)
    (hi : i ∈ starts u.length os) (o : Op k p) (r : Word) (ne : r ≠ [])
    (e : (u ++ bits os).drop i = put o r) :
    let j := i+(put o []).length
    j ∈ starts u.length os ∧ ∀ l, i < l → l < j → l ∉ starts u.length os := by
  induction os generalizing u with
  | nil => simp [starts] at hi
  | cons a os ih =>
    rw [starts] at hi ⊢
    rw [show bits (a :: os) = put a (bits os) from rfl] at e
    rcases List.mem_cons.mp hi with rfl | m
    · rw [List.drop_left] at e
      have eq := congrArg (Instructions.read k p) e
      rw [read_put,read_put] at eq
      cases eq
      refine ⟨?_,?_⟩
      · cases os with
        | nil => exact False.elim (ne rfl)
        | cons => simp [starts]
      · intro l lo up hl
        rcases List.mem_cons.mp hl with rfl | mem
        · omega
        exact Nat.not_lt_of_le (((ordered _ os).2 _ mem).1) up
    · rw [OpPositions.append a (bits os),← List.append_assoc] at e
      have low := ((ordered _ os).2 _ m).1
      rw [← List.length_append] at m ⊢
      obtain ⟨yes,no⟩ := ih _ m e
      refine ⟨List.mem_cons_of_mem _ yes,?_⟩
      intro l lo up hl
      rcases List.mem_cons.mp hl with rfl | mem
      · omega
      exact no _ lo up mem

theorem child {o : Op x.players x.atoms} {r : Word} (m : Mark x i)
    (e : (encodeFormula x).drop i = put o (putTree f r)) :
    let j := i+(put o []).length
    Gap x i j ∧ At x j f := by
  have mem (l : Nat) : Mark x l ↔ l ∈ positions x := by
    simp [Mark,SATMarks.marked_iff,Int.ofNat_inj]
  have ne : putTree f r ≠ [] := by cases f <;> simp [putTree]
  have a := adjacent (code x.tree) (data x) i ((mem i).mp m) o (putTree f r) ne
  rw [show bits (code x.tree) = putTree x.tree [] from same_bits ..,← SATIndex.split] at a
  obtain ⟨yes,no⟩ := a e
  have mark := (mem _).mpr yes
  have low := width o
  exact ⟨⟨by omega,mark,fun l lo up h => no l lo up ((mem l).mp h)⟩,
    mark,r,by rw [← List.drop_drop,e,OpPositions.append o (putTree f r),List.drop_left]⟩

theorem negChild (h : At x i (.neg f)) : Gap x i (i+3) ∧ At x (i+3) f := by
  obtain ⟨r,e⟩ := h.2
  exact child (o := .neg) (r := r) h.1 e

theorem nextChild {c : Vector Bool x.players} (h : At x i (.next c f)) :
    Gap x i (i+(3+x.players)) ∧ At x (i+(3+x.players)) f := by
  obtain ⟨r,e⟩ := h.2
  have a := child (o := .next c) (f := f) (r := r) h.1 e
  rw [show (put (.next c : Op x.players x.atoms) []).length = 3+x.players by
    simp [put]; omega] at a
  exact a

theorem temporal {d : Kind} (h : At x i f) (legal : d ∈ kinds (payload f))
    (gen : d = .step ∨ d = .negStep) : Gap x i (i+(3+x.players)) := by
  obtain ⟨r,e⟩ := h.2
  cases f with
  | always c a =>
    have u := child (o := .always c) (f := a) (r := r) h.1 e
    rw [show (put (.always c : Op x.players x.atoms) []).length = 3+x.players by
      simp [put]; omega] at u
    exact u.1
  | «until» c a b =>
    have u := child (o := .until c) (f := a) (r := putTree b r) h.1 e
    rw [show (put (.until c : Op x.players x.atoms) []).length = 3+x.players by
      simp [put]; omega] at u
    exact u.1
  | _ => rcases gen with rfl | rfl <;> simp [kinds,payload,putTree] at legal

end ATL.Complexity.SATSite
