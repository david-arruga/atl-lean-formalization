import ATL.Complexity.HardRules

/-! Any model of the formula gives a genuine accepting cell claim.
The time field supplies the induction measure even on cyclic models. -/
namespace ATL.Complexity.HardSound
open HardNames HardLogic HardField HardAddress HardTriple HardRules Circular
variable {n a p : Nat} (M : Machine n a) (N : Names n a p) (d : Nat) (w : List Bool)
variable {S : Type} (G : Graph S p)
local notation "H" => horizon d
local notation "R" => rule M N d w

theorem claim (hw : w.length ≤ H) (k : Nat) (s : S) (i : Index H) (x : Cell n a)
    (bound : k < 2^d) (time : Holds G s N.time d k)
    (place : Holds G s N.place (d+2) i.val) (value : G.label s (N.cell x))
    (global : sat G s (ag R)) :
    (M.circle H w).Claim M k i x := by
  induction k generalizing s i x with
  | zero =>
    have step := now G s R global
    simp only [rule,conj,implies] at step
    have zero := (equals_iff G s N.time d 0 0 time bound bound).mpr rfl
    have init := (HardSeed.correct M N d w G s hw i place).mp (step.2.1 zero)
    obtain ⟨y,hy⟩ := (one_iff N G s).mp step.1
    exact ((hy _).mp init).trans ((hy _).mp value).symm
  | succ k ih =>
    have step := now G s R global
    simp only [rule,conj,implies,neg] at step
    have nz : ¬ sat G s (equals N.time d 0) := by
      rw [equals_iff G s N.time _ _ _ time bound (Nat.two_pow_pos d)]
      omega
    obtain ⟨clock,moves,check⟩ := step.2.2 nz
    have time' := (HardStep.clock_iff G s N.time d _ time (by omega)).mp clock
    have place' := (movement_iff N d G s i place).mp moves
    have premise (t : Tag) (y : Cell n a) (h : Has N G s t y) :
        (M.circle H w).Claim M k (offset i t) y := by
      obtain ⟨u,edge,tag,label⟩ := h
      exact ih u _ y (by omega) (time' u edge) (place' t u edge tag) label
        (later G s R global u edge)
    obtain ⟨l,c,r,eq,hl,hc,hr⟩ := (local_iff M N G s).mp check x value
    exact ⟨l,c,r,eq,premise .left l hl,premise .center c hc,premise .right r hr⟩

theorem report (hw : w.length ≤ H) (s : S) (h : sat G s (formula M N d w)) :
    (M.circle H w).Reports M H true := by
  rw [formula,conj,conj,accept_iff] at h
  obtain ⟨time,⟨b,q,acc,label⟩,global⟩ := h
  obtain ⟨j,lt,place⟩ := exists_value G s N.place (d+2)
  let i : Index H := ⟨j,by rw [horizon,width_clock]; exact lt⟩
  have bound : H < 2^d := by unfold horizon; have := Nat.two_pow_pos d; omega
  have ht : Holds G s N.time d H := by
    simpa only [equals,all_iff,List.mem_range,literal_iff,Holds] using time
  exact ⟨i,b,q,claim M N d w G hw H s i _ bound ht place label global,acc⟩

end ATL.Complexity.HardSound
