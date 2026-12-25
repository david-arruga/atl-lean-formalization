import ATL.Satisfiability.TreeMachine

/-! A finite alphabet for an arbitrary ambient proposition type.
The same proposition at different occurrences gets one shared index.
Only its valuation at the current input address can affect an atom test. -/
namespace ATL.TreeAutomaton
open Model.Moore FinalTree
variable {n k : Nat} {Atom S : Type}

def occurrences : Formula (Fin n) Atom → List Atom
  | .atom a => [a]
  | .neg f | .next _ f | .always _ f => occurrences f
  | .disj f g | .until _ f g => occurrences f ++ occurrences g

theorem base_mem (f : Formula (Fin n) Atom) : f.baseAtom ∈ occurrences f := by
  induction f <;> simp_all [Formula.baseAtom, occurrences]

noncomputable section
open Classical

def names (f : Formula (Fin n) Atom) := (occurrences f).eraseDups

theorem names_spec (f : Formula (Fin n) Atom) :
    (names f).Nodup ∧ (names f).length ≤ f.nodeCount := by
  obtain ⟨nd, le⟩ := eraseDups_spec (occurrences f)
  refine ⟨nd, Nat.le_trans le ?_⟩
  clear nd le
  induction f <;> simp only [occurrences, List.length_append, List.length_cons,
    List.length_nil, Formula.nodeCount] <;> omega

def index (f : Formula (Fin n) Atom) (a : Atom) : Fin (names f).length :=
  if h : a ∈ names f then (List.mem_iff_get.mp h).choose
  else ⟨0, List.length_pos_of_mem (show f.baseAtom ∈ names f by
    simpa [names] using base_mem f)⟩

theorem decode (f : Formula (Fin n) Atom) {a} (h : a ∈ occurrences f) :
    (names f).get (index f a) = a := by
  have mem : a ∈ names f := List.mem_eraseDups.mpr h
  rw [index, dif_pos mem]
  exact (List.mem_iff_get.mp mem).choose_spec

def number {p : Nat} (i : Atom → Fin p) : Formula (Fin n) Atom → Form n p
  | .atom a => .atom (i a)
  | .neg f => .neg (number i f)
  | .disj f g => .disj (number i f) (number i g)
  | .next A f => .next A (number i f)
  | .always A f => .always A (number i f)
  | .until A f g => .until A (number i f) (number i g)

theorem number_length {p : Nat} (i : Atom → Fin p) (f : Formula (Fin n) Atom) :
    (number i f).nodeCount = f.nodeCount := by
  induction f <;> simp_all [number, Formula.nodeCount]

theorem number_truth {p : Nat} (i : Atom → Fin p) (f : Formula (Fin n) Atom)
    (F : Frame n S) (V : S → Atom → Prop) (W : S → Fin p → Prop)
    (agree : ∀ s a, a ∈ occurrences f → W s (i a) = V s a) :
    (F.model W).Satisfies (number i f) = (F.model V).Satisfies f := by
  induction f with
  | atom a => exact funext fun s => agree s a (.head _)
  | neg g ih | next _ g ih | always _ g ih =>
    funext s
    simp only [number, Model.Satisfies, Model.Enforces, ih agree]
    <;> rfl
  | disj g t ih jh | «until» _ g t ih jh =>
    have l := ih fun s a h => agree s a (by rw [occurrences]; exact List.mem_append_left _ h)
    have r := jh fun s a h => agree s a (by rw [occurrences]; exact List.mem_append_right _ h)
    funext s
    simp only [number, Model.Satisfies, Model.Enforces, l, r]
    <;> rfl

def numbered (f : Formula (Fin n) Atom) := number (index f) f

theorem numbered_sat (players : 0 < n) (f : Formula (Fin n) Atom) :
    ConcurrentSat players (numbered f) ↔ ConcurrentSat players f := by
  constructor
  · rintro ⟨S, F, W, s, h⟩
    refine ⟨S, F, fun t a => W t (index f a), s, ?_⟩
    rw [← number_truth (index f) f F _ W (fun _ _ _ => rfl)]
    exact h
  · rintro ⟨S, F, V, s, h⟩
    refine ⟨S, F, fun t j => V t ((names f).get j), s, ?_⟩
    rw [numbered, number_truth (index f) f F V _ (fun t _ mem => congrArg (V t) (decode f mem))]
    exact h

/-- All input labellings, including ones on an infinite vocabulary. -/
theorem projected_language (hk : 0 < k) (f : Formula (Fin n) Atom)
    (V : Addr n k → Atom → Prop) :
    (machine k false (numbered f)).Accepts (fun t j => V t ((names f).get j)) ↔
      (regularTree hk V).Satisfies f [] := by
  rw [language hk]
  let F : Frame n (Addr n k) :=
    ⟨fun _ _ => k, fun _ _ => hk, fun t j => MoveTable.childIndex j :: t⟩
  exact Iff.of_eq (congrFun (number_truth (index f) f F V (fun t j => V t ((names f).get j))
    (fun t _ mem => congrArg (V t) (decode f mem))) [])

theorem projected_nonempty (players : 0 < n) (f : Formula (Fin n) Atom) :
    ConcurrentSat players f ↔
      ∃ V, (machine (uniformMoves n f.nodeCount) false (numbered f)).Accepts V := by
  rw [← numbered_sat players f, satisfiable players (numbered f)]
  exact Iff.of_eq (congrArg (fun m => ∃ V, (machine (uniformMoves n m) false (numbered f)).Accepts V)
    (number_length (index f) f))

end
end ATL.TreeAutomaton
