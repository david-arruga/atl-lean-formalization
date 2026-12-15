import ATL.Complexity.RowMotion

/-! A backward search stops on a row start (false) or on the blank
delimiter (true). The caller chooses how to interpret the exit. -/
namespace ATL.Complexity.RowSeek
open Encoding DecisionLink TickPath RowOffsets RowTrack RowOrder ProgramIndex RegionTape
  AtomSite RowLookup

def machine : Machine 3 45 where
  start := 0
  answer p := if p == 0 then none else some (p == 2)
  transition _ y :=
    if (RowTrack.read y).1 then ⟨1,y,.stay⟩
    else if (RowTrack.read y).2 = .blank then ⟨2,y,.stay⟩ else ⟨0,y,.left⟩

variable (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (ys : Strip)
def layer := tape (marks x) (store (fixed x j) ys)

theorem dataCell (h : Here x j a) (i : Int) (l : -3 < i) (u : i ≤ (data x).length) :
    RowTrack.read (layer x j ys i) = (marks x i,result x i) := by
  have := ((OpPositions.ordered (data x).length (Instructions.code x.formula)).2 j h.1).1
  rw [layer,tape,unpack,keep _ _ _ (by omega),fixed,RegionTape.write,if_neg (by omega)]

theorem sweep (h : Here x j a) (i k : Int) (l : -3 ≤ i) (u : k ≤ (data x).length)
    (lt : i < k) (gap : ∀ t, i < t → t < k → marks x t = false) :
    let s := layer x j ys
    Path machine ⟨0,k-1,s⟩ (k-i-1).toNat ⟨0,i,s⟩ := by
  have ge := ((OpPositions.ordered (data x).length (Instructions.code x.formula)).2 j h.1).1
  have cap := (span x j a h).1
  have z := RowMotion.left (M := machine) (p := 0) (s := layer x j ys) i (k-i-1).toNat rfl (by
    intro t l' u'
    have nz := (ReturnMark.safe x t (by omega) (by omega)).1
    simp [machine,dataCell x j a ys h t (by omega) (by omega),gap t l' (by omega),nz])
  rw [show i+((k-i-1).toNat : Int) = k-1 by omega] at z
  exact z

theorem hit (h : Here x j a) (r : Fin x.states.val) :
    let i := RowLookup.first x r
    let k := cut x (r.val+1)
    let s := layer x j ys
    Call machine ((k : Int)-1) s (k-i) false i s := by
  let i := RowLookup.first x r
  let k := cut x (r.val+1)
  have lt : i < k := by
    obtain ⟨p,q⟩ := inside x r a
    exact Nat.lt_of_le_of_lt p q
  have u : k ≤ (data x).length := by rw [← endRows]; exact mono x r.isLt
  have z := sweep x j a ys h i k (by omega) (by omega) (by omega) (between x r)
  have b := RowMotion.step machine (layer x j ys) i 0 1 .stay rfl (by
    simp [machine,dataCell x j a ys h i (by omega) (by omega),
      (marked x i).2 ⟨r,rfl⟩])
  rw [show (i : Int)+Motion.stay.offset = i by simp [Motion.offset]] at b
  have g := join z b
  rw [show ((k : Int)-i-1).toNat+1 = k-i by omega] at g
  exact ⟨1,g,rfl⟩

end ATL.Complexity.RowSeek
