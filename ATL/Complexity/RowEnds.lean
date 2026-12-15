import ATL.Complexity.RowSeek

/-! Enter the last row via the first program mark. Detect exhaustion
at −3, never at an ordinary zero bit. -/
namespace ATL.Complexity.RowEnds
open Encoding DecisionLink DecisionSeq TickPath RowOffsets RowTrack RowOrder ProgramIndex
  RegionTape AtomSite RowLookup RowSeek FencedPrefix

def forward : Machine 2 45 where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ y :=
    if (BitTrack.read (RowTrack.read y).2).1 then ⟨1,y,.left⟩ else ⟨0,y,.right⟩

abbrev last := follow forward RowSeek.machine.flip

variable (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (ys : Strip)

theorem miss (h : Here x j a) :
    let i := RowLookup.first x (zero x)
    let s := layer x j ys
    Call RowSeek.machine ((i : Int)-1) s (i+3) true (-3) s := by
  let i := RowLookup.first x (zero x)
  have l : i < (data x).length := upper x _
  have gap (t : Int) (u : t < i) : marks x t = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,marked]
    rintro ⟨r,rfl⟩
    have le : i ≤ RowLookup.first x r := by
      unfold i; rw [atRow,atRow]; exact mono x (Nat.zero_le _)
    omega
  have p := sweep x j a ys h (-3) i (by omega) (by omega) (by omega) (fun t _ u => gap t u)
  have b := RowMotion.step RowSeek.machine (layer x j ys) (-3) 0 2 .stay rfl (by
    simp [RowSeek.machine,layer,RowTrack.tape,RowTrack.unpack,gap (-3) (by omega),
      keep _ _ (-3) (by omega),TagEntry.clear x j (-3) (by omega)])
  have z := join p b
  rw [show ((i : Int)- -3-1).toNat+1 = i+3 by omega] at z
  exact ⟨2,z,rfl⟩

theorem scan (h : Here x j a) (i : Nat) (le : i ≤ (data x).length) :
    let s := layer x j ys
    Call forward i s ((data x).length-i+1) true (((data x).length : Int)-1) s := by
  let k := (data x).length
  have p := RowMotion.right (M := forward) (s := layer x j ys) (p := 0) i (k-i) rfl (by
    intro t l u
    have no : (BitTrack.read (result x t)).1 = false := by
      apply Bool.eq_false_iff.mpr
      rw [Ne,ProgramMarks.marked_iff]
      rintro ⟨r,m,rfl⟩
      have ge : k ≤ r := ((OpPositions.ordered _ (Instructions.code x.formula)).2 r m).1
      omega
    simp [forward,dataCell x j a ys h t (by omega) (by unfold k at u; omega),no])
  rw [show (i : Int)+((k-i : Nat) : Int) = k by unfold k; omega] at p
  have b := RowMotion.step forward (layer x j ys) k 0 1 .left rfl (by
    have e := (ProgramMarks.marked_iff x k).2 ⟨_,DualIndex.root x,rfl⟩
    simp [forward,dataCell x j a ys h k (by omega) (by unfold k; omega),e])
  rw [show (k : Int)+Motion.left.offset = k-1 by simp [Motion.offset]; omega] at b
  exact ⟨1,join p b,rfl⟩

theorem reach (h : Here x j a) (r : Fin x.states.val) (e : r.val+1 = x.states.val) :
    let s := layer x j ys
    ∃ t ≤ 2*(encodeGame x).length+1, Call last (RowLookup.first x (zero x)) s t true
      (RowLookup.first x r) s := by
  have p := scan x j a ys h _ (Nat.le_of_lt (upper x (zero x)))
  have z := RowMotion.flip (hit x j a ys h r)
  rw [e,endRows] at z
  have := (ReadoutPrefix.cap x).2
  exact ⟨_,by omega,pass p z⟩

end ATL.Complexity.RowEnds
