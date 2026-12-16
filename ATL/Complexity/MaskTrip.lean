import ATL.Complexity.MaskShuttle

/-! A complete round trip from the current instruction bit. -/
namespace ATL.Complexity.MaskTrip
open Encoding TickPath MaskShuttle TrackProduct TransportMotion DecisionLink MenuCarry

variable (d : Setup) (w : Word) (i : Int) (b : Bool)
local notation "A" => d.stop
local notation "F" => d.fence
local notation "S" => stage d w none
local notation "T" => stage d w (some i)

theorem seek (j : Int) (le : j ≤ i) (h : F < i) :
    Path machine ⟨0,j,T⟩ ((i-j).toNat+1) ⟨1,i-1,S⟩ := by
  have a : Path machine ⟨0,j,T⟩ (i-j).toNat ⟨0,i,T⟩ := by
    apply ascend _ _ le
    · rfl
    intro k _ u
    have ne : pins F (some i) k ≠ .input true := by
      simp [pins,show i ≠ k by omega]
      split <;> nofun
    simp [machine,stage,cell,unpack,ne]
  refine join a ?_
  apply write (m := .left)
  · rfl
  · simp [machine,stage,cell,unpack,pins,show i ≠ F by omega]
  · intro k ne
    simp [stage,pins,Ne.symm ne]

theorem pickup (h : F < i) (e : (FieldCell.read (d.data i)).2 = .input b) :
    Path machine ⟨1,i,S⟩ 1 ⟨go b,i-1,T⟩ := by
  apply write (m := .left) rfl
  · cases b <;> simp [machine,stage,cell,unpack,pins,show i ≠ F by omega,e] <;> rfl
  · intro k ne
    simp [stage,pins,Ne.symm ne]

theorem carry (h : F < i) :
    Path machine ⟨go b,i-1,T⟩ ((i-1-A).toNat+1) ⟨fill b,A+1,T⟩ := by
  have a : Path machine ⟨go b,i-1,T⟩ (i-1-A).toNat ⟨go b,A,T⟩ := by
    apply descend _ _ (by have := d.sep; omega)
    · cases b <;> rfl
    intro k l _
    cases b <;> simp [machine,stage,cell,unpack,go,miss d w k l]
  refine join a ?_
  apply InputCursor.unchanged (m := .right) _ rfl
  · cases b <;> simp [machine,stage,cell,unpack,go,atStop,fill]
  · cases b <;> rfl

theorem append :
    Path machine ⟨fill b,A+1,T⟩ (w.length+1)
      ⟨6,A+w.length,stage d (w ++ [b]) (some i)⟩ := by
  have a : Path machine ⟨fill b,A+1,T⟩ w.length ⟨fill b,A+w.length+1,T⟩ := by
    rw [show A+w.length+1 = A+1+w.length by omega]
    apply TransportMotion.right
    · cases b <;> rfl
    intro k l u
    have ne := full d w k (by omega) (by omega)
    cases b <;> simp [machine,stage,cell,unpack,fill,ne]
  refine join a ?_
  rw [show (⟨6,A+w.length,stage d (w ++ [b]) (some i)⟩ : Config 9 QueryTransport.total) =
    ⟨6,A+w.length+1+Motion.left.offset,stage d (w ++ [b]) (some i)⟩ by
      simp [Motion.offset]; omega]
  apply write (m := .left)
  · cases b <;> rfl
  · cases b <;> simp [machine,stage,cell,unpack,fill,vacant,extend]
  · intro k ne
    rw [stage,stage,rest d w b k ne]

theorem back (n : Nat) :
    Path machine ⟨6,A+n,T⟩ (n+1) ⟨0,A+1,T⟩ := by
  refine join (left A n rfl ?_) ?_
  · intro k l _
    simp [machine,stage,cell,unpack,miss d w k l]
  · apply InputCursor.unchanged (m := .right) rfl rfl
    simp [machine,stage,cell,unpack,atStop]

end ATL.Complexity.MaskTrip
