import ATL.Complexity.UntilMachine

/-! Enter the final alphabet directly from the raw input bits. There
is no assumption of an initial tape pre-encoded by a caller. -/
namespace ATL.Complexity.FullBoot
open Encoding DecisionLink TickPath TrackProduct TransportMotion FrozenTrack

def wrap (s : Tape 45) := tape empty (RegionLift.wrap s)
def encode (z : Symbol 45) := pack (.blank : Symbol 21) (RegionLift.encode z)

theorem point (s : Tape 45) (j : Int) : wrap s j = encode (s j) := rfl
theorem notBlank (b : Bool) : encode (.input b) ≠ .blank := by
  cases b <;> decide

abbrev wide {n : Nat} (M : Machine n 45) := lift view (RegionLift.lift M)

theorem preserve {n : Nat} {M : Machine n 45} {s v : Tape 45} {i j : Int} {t : Nat} {b : Bool}
    (p : Call M i s t b j v) : Call (wide M) i (wrap s) t b j (wrap v) :=
  liftCall empty (RegionLift.call p)

def machine : Machine 3 width where
  start := 0
  answer p := if p == 2 then some true else none
  transition p z :=
    if p == 0 then match z with
      | .input b => ⟨0,encode (.input b),.right⟩
      | _ => ⟨1,z,.left⟩
    else if z == .blank then ⟨2,z,.right⟩ else ⟨1,z,.left⟩

variable (w : Word)
def stage (n : Nat) : Tape width := fun j =>
  if j < n then wrap (Machine.initialTape w) j else Machine.initialTape w j

theorem start : stage w 0 = Machine.initialTape w := by
  funext j
  simp only [stage,Int.natCast_zero]
  split
  · rename_i h
    rw [point,Machine.initialTape_blank _ _ (.inl h),Machine.initialTape_blank _ _ (.inl h)]
    rfl
  · rfl

theorem finish : stage w w.length = wrap (Machine.initialTape w) := by
  funext j
  unfold stage
  split
  · rfl
  · rename_i h
    rw [point,Machine.initialTape_blank _ _ (.inr (by omega)),Machine.initialTape_blank _ _ (.inr (by omega))]
    rfl

theorem forward (n : Nat) (le : n ≤ w.length) :
    Path machine ⟨0,0,Machine.initialTape w⟩ n ⟨0,n,stage w n⟩ := by
  induction n with
  | zero => rw [start]; exact .refl _
  | succ n ih =>
    rw [Int.natCast_succ]
    refine join (ih (by omega)) ?_
    apply write (m := .right) rfl
    · simp [stage,machine,show (n : Int) < n+1 by omega,point,Machine.initialTape_get _ _ le]
    · intro j ne
      simp only [stage,show j < ((n+1 : Nat) : Int) ↔ j < n by omega]

theorem call :
    Call machine 0 (Machine.initialTape w) (2*w.length+2) true 0
      (wrap (Machine.initialTape w)) := by
  let v := wrap (Machine.initialTape w)
  have a := forward w w.length (by omega)
  rw [finish] at a
  have b : Path machine ⟨0,w.length,v⟩ 1 ⟨1,(w.length : Int)-1,v⟩ := by
    apply InputCursor.unchanged (m := .left) rfl rfl
    have e : v w.length = .blank := by
      unfold v; rw [point,Machine.initialTape_blank _ _ (.inr (by omega))]; rfl
    rw [e]; rfl
  have d : Path machine ⟨1,(w.length : Int)-1,v⟩ w.length ⟨1,-1,v⟩ := by
    rw [show (w.length : Int)-1 = -1+w.length by omega]
    apply TransportMotion.left _ _ rfl
    intro k l u
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have ne : v j ≠ .blank := by
      unfold v; rw [point,Machine.initialTape_get _ _ (by omega)]; exact notBlank _
    simp [machine,ne]
  have e : Path machine ⟨1,-1,v⟩ 1 ⟨2,0,v⟩ := by
    apply InputCursor.unchanged (m := .right) rfl rfl
    have z : v (-1) = .blank := by
      unfold v; rw [point,Machine.initialTape_blank _ _ (.inl (by omega))]; rfl
    rw [z]; rfl
  rw [show 2*w.length+2 = w.length+1+w.length+1 by omega]
  exact ⟨2,join (join (join a b) d) e,rfl⟩

end ATL.Complexity.FullBoot
