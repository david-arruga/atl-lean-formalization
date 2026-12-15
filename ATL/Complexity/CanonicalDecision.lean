import ATL.Complexity.WordValidator
import ATL.Encoding.FlatEval

/-! A decider promised a canonical word can be composed with validation.
There is no bound or termination requirement on its other inputs.
The two machines need not use the same work alphabet. -/
namespace ATL.Complexity.CanonicalDecision
open Encoding DecisionLink DecisionSeq WordValidator

variable {n a : Nat} {M : Machine n a} {T : Nat → Nat} {L : Language}

def OnImage (M : Machine n a) (L : Language) (T : Nat → Nat) :=
  ∀ x : GameInput, let w := encodeGame x
    ∃ t ≤ T w.length, ∃ b, M.FirstHalt w t b ∧ (b = true ↔ L w)

theorem enlarge (h : OnImage M L T) (c : Nat) (le : a ≤ c) :
    ∃ N : Machine n c, OnImage N L T := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨AlphabetLift.extend d M,fun x => ?_⟩
  obtain ⟨t,l,b,f,ok⟩ := h x
  obtain ⟨y,p,e⟩ := (TickPath.first_iff ..).mp f
  have z := AlphabetLift.path d p
  have start : AlphabetLift.image d (M.initial (encodeGame x)) =
      (AlphabetLift.extend d M).initial (encodeGame x) := by
    simp [AlphabetLift.image,Machine.initial,AlphabetLift.initial,AlphabetLift.extend]
  rw [start] at z
  exact ⟨t,l,b,(TickPath.first_iff ..).mpr ⟨_,z,e⟩,ok⟩

theorem compose (h : OnImage M L T) :
    DTime (fun k => time k + T k) (fun w => canonical w ∧ L w) := by
  obtain ⟨N,ok⟩ := enlarge h (9+a) (Nat.le_add_left ..)
  refine ⟨_,_,follow (AlphabetLift.extend a machine) N,fun w => ?_⟩
  obtain ⟨t,le,i,v,x,post⟩ := WordValidator.call w
  have y := AlphabetLift.call a x
  rw [AlphabetLift.initial] at y
  cases e : GameScan.valid w with
  | false =>
    rw [e] at y
    have no : ¬ canonical w := by
      intro c
      have := (GameScan.valid_iff w).mpr c
      exact Bool.false_ne_true (e.symm.trans this)
    exact ⟨t,Nat.le_trans le (Nat.le_add_right ..),false,(initial (fail N y)).1,by simp [no]⟩
  | true =>
    obtain ⟨rfl,rfl⟩ := post e
    rw [e,AlphabetLift.initial] at y
    have yes : canonical w := (GameScan.valid_iff w).mp e
    obtain ⟨z,rfl⟩ := (GameScan.valid_iff w).mp e
    obtain ⟨u,l,b,f,c⟩ := ok z
    obtain ⟨⟨q,j,v⟩,p,g⟩ := (TickPath.first_iff ..).mp f
    have call : Call N 0 (Machine.initialTape (encodeGame z)) u b j v := ⟨q,p,g⟩
    exact ⟨_,Nat.add_le_add le l,b,(initial (pass y call)).1,by simp [yes,c]⟩

theorem polynomial_image (h : OnImage M L T) (c d : Nat) (bound : ∀ i, T i ≤ c*(i+2)^d) :
    InP (fun w => canonical w ∧ L w) := by
  apply InP.of_bound (compose h) (111*3^6+c) (6+d)
  intro k
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans (polynomial k) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by omega)))) (Nat.le_trans (bound k)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

def target (w : Word) : Prop := modelCheck w = true

theorem restricted : (fun w => canonical w ∧ target w) = target := by
  funext w
  apply propext
  exact and_iff_right_of_imp fun h => by
    obtain ⟨x,e,_⟩ := (modelCheck_iff w).mp h
    exact ⟨x,e⟩

theorem membership_iff :
    InP target ↔ ∃ n a, ∃ M : Machine n a, ∃ c d : Nat,
      OnImage M target (fun i => c*(i+2)^d) := by
  constructor
  · rintro ⟨d,n,a,M,h⟩
    exact ⟨n,a,M,1,d,fun x => by simpa using h (encodeGame x)⟩
  · rintro ⟨n,a,M,c,d,h⟩
    rw [← restricted]
    exact polynomial_image h c d (fun _ => Nat.le_refl _)

end ATL.Complexity.CanonicalDecision
