import ATL.Complexity.HardTriple

/-! Initial-row clauses mention addresses zero through the input
length. This covers the head at zero even on an empty input. -/
namespace ATL.Complexity.HardSeed
open HardNames HardLogic HardField HardAddress Circular

variable {n a p : Nat} (M : Machine n a) (N : Names n a p) (d : Nat) (w : List Bool)

def start (j : Nat) := (M.initial w).row j

def seed :=
  let ids := List.range (w.length+1)
  let atId := equals N.place (d+2)
  both (every (N.tag .center) ids fun j => imp (atId j) (.atom (N.cell (start M w j))))
    (imp (.neg (anyOf (N.tag .center) ids atId)) (.atom (N.cell ⟨.blank,none⟩)))

theorem outside (j : Nat) (gt : w.length < j) : start M w j = ⟨.blank,none⟩ := by
  unfold start Config.row
  have ne : (j : Int) ≠ (M.initial w).head := by simp [Machine.initial]; omega
  rw [if_neg ne]
  exact congrArg (fun z => Cell.mk z none) (Machine.initialTape_blank w j (.inr (by omega)))

variable {S : Type} (G : Graph S p) (s : S)

theorem correct (hw : w.length ≤ horizon d) (i : Index (horizon d))
    (h : Holds G s N.place (d+2) i.val) :
    sat G s (seed M N d w) ↔ G.label s (N.cell ((M.circle (horizon d) w).seed i)) := by
  have fit (j : Nat) (lt : j < w.length+1) : j < 2^(d+2) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : d ≤ d+2)
    unfold horizon at hw
    have := Nat.two_pow_pos d
    omega
  have eq (j : Nat) (lt : j < w.length+1) :=
    equals_iff G s N.place _ _ j h (fits d i) (fit j lt)
  change _ ↔ G.label s (N.cell (start M w i.val))
  simp only [seed,conj,all_iff,List.mem_range,implies,atom,neg,any_iff]
  constructor
  · rintro ⟨inside,out⟩
    by_cases lt : i.val < w.length+1
    · exact inside _ lt ((eq _ lt).mpr rfl)
    rw [outside M w _ (by omega)]
    exact out (by rintro ⟨j,hj,b⟩; have := (eq j hj).mp b; omega)
  · intro yes
    constructor
    · intro j lt b
      rw [← (eq j lt).mp b]
      exact yes
    · intro no
      have gt : w.length < i.val := by
        by_cases lt : i.val < w.length+1
        · exact (no ⟨_,lt,(eq _ lt).mpr rfl⟩).elim
        omega
      rwa [outside M w _ gt] at yes

end ATL.Complexity.HardSeed
