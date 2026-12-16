import ATL.Complexity.MaskTrip

/-! The two journeys in each round have complementary lengths.
Their sum is independent of the progress of the copy. -/
namespace ATL.Complexity.MaskCopy
open Encoding TickPath MaskShuttle TrackProduct TransportMotion DecisionLink MenuCarry MaskTrip

variable (d : Setup) (w : Word)
local notation "A" => d.stop
local notation "F" => d.fence

def span := (F-A).toNat
def roundCost (k : Nat) := 2*(span d+k)+3
def cost (k : Nat) := (span d+k+2)+k*roundCost d k+(span d+1)

theorem round (n : Nat) (b : Bool)
    (e : (FieldCell.read (d.data (F+n+1))).2 = .input b) :
    Path machine ⟨1,F+n+1,stage d w none⟩ (roundCost d (n+1+w.length))
      ⟨1,F+n,stage d (w ++ [b]) none⟩ := by
  let i := F+n+1
  have h : F < i := by unfold i; omega
  have sep := d.sep
  have a := pickup d w i b h e
  have g := carry d w i b h
  have f := MaskTrip.append d w i b
  have u := MaskTrip.back d (w ++ [b]) i w.length
  have p := seek d (w ++ [b]) i (A+1) (by omega) h
  have z := join (join (join (join a g) f) u) p
  rw [show i-1 = F+n by unfold i; omega] at z
  rw [show roundCost d (n+1+w.length) = 1+((F+n-A).toNat+1)+(w.length+1)+(w.length+1)+((i-(A+1)).toNat+1) by unfold i roundCost span; omega]
  exact z

def Matches : Word → Prop := fun xs =>
  ∀ n : Nat, n < xs.length → (FieldCell.read (d.data (F+n+1))).2 = .input xs[n]!

theorem loop (xs : Word) (matchBits : Matches d xs) :
    Path machine ⟨1,F+xs.length,stage d w none⟩
      (xs.length*roundCost d (xs.length+w.length))
      ⟨1,F,stage d (w ++ xs.reverse) none⟩ := by
  obtain ⟨ys,rfl⟩ : ∃ ys : Word, xs = ys.reverse := ⟨xs.reverse,by simp⟩
  induction ys generalizing w with
  | nil => simp; exact .refl _
  | cons y zs ih =>
    let ys := zs.reverse
    rw [List.reverse_cons] at matchBits ⊢
    let b := y
    change Matches d (ys ++ [b]) at matchBits
    have e := matchBits ys.length (by simp)
    rw [getElem!_pos _ _ (by simp)] at e
    simp at e
    have m : Matches d ys := by
      intro n lt
      have g := matchBits n (by simp; omega)
      rw [getElem!_pos _ _ (by simp; omega),List.getElem_append_left lt] at g
      rw [getElem!_pos ys n lt]
      exact g
    have p := round d w ys.length b e
    have u := ih (w ++ [b]) m
    simp only [List.length_append,List.length_singleton,
      show zs.reverse.length+(w.length+1) = zs.reverse.length+1+w.length by omega] at u
    simp only [List.reverse_append,List.reverse_singleton,List.length_append,List.length_singleton,
      Int.natCast_add,Int.natCast_one,← Int.add_assoc,← List.append_assoc,Nat.succ_mul]
    rw [Nat.add_comm (ys.length*_)]
    exact join p u

theorem finish :
    Path machine ⟨1,F,stage d w none⟩ (span d+1)
      ⟨8,A,QueryTransport.store (TrackProduct.tape d.data (row d w))⟩ := by
  let v := QueryTransport.store (TrackProduct.tape d.data (row d w))
  have a : Path machine ⟨1,F,stage d w none⟩ 1 ⟨7,F-1,v⟩ := by
    apply write (m := .left) rfl
    · simp [machine,stage,cell,unpack,pins,v,QueryTransport.store,tape,QueryTransport.blank]
    · intro j ne
      simp [v,QueryTransport.store,tape,QueryTransport.blank,stage,cell,pins,ne]
  have sep := d.sep
  have g : Path machine ⟨7,F-1,v⟩ (F-1-A).toNat ⟨7,A,v⟩ := by
    apply descend _ _ (by omega) rfl
    intro k l _
    simp [machine,v,QueryTransport.store,tape,unpack,miss d w k l]
  have u : Path machine ⟨7,A,v⟩ 1 ⟨8,A+Motion.stay.offset,v⟩ := by
    apply InputCursor.unchanged rfl rfl
    simp [machine,v,QueryTransport.store,tape,unpack,atStop]
  rw [show span d+1 = 1+(F-1-A).toNat+1 by unfold span; omega]
  simpa only [Motion.offset,Int.add_zero] using join (join a g) u

def initial (k : Nat) := stage d [] (some (F+k+1))

theorem call (m : Matches d w) :
    Call machine A (initial d w.length) (cost d w.length) true A
      (QueryTransport.store (TrackProduct.tape d.data (row d w.reverse))) := by
  have sep := d.sep
  have a := seek d [] (F+w.length+1) A (by omega) (by omega)
  rw [show F+w.length+1-1 = F+w.length by omega,
    show (F+w.length+1-A).toNat+1 = span d+w.length+2 by unfold span; omega] at a
  have p := loop d [] w m
  simp only [List.nil_append,List.length_nil,Nat.add_zero] at p
  exact ⟨8,join (join a p) (finish d w.reverse),rfl⟩

end ATL.Complexity.MaskCopy
