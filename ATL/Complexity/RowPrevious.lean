import ATL.Complexity.RowEnds

/-! Enter at the label just copied. First go to the current start,
then search strictly left. On exhaustion recover the original label
cursor so the old exit contract is retained. -/
namespace ATL.Complexity.RowPrevious
open Encoding DecisionLink DecisionSeq TickPath RowOffsets RowTrack RowOrder ProgramIndex
  RegionTape AtomSite RowLookup RowSeek FencedPrefix LabelAddress

def current : Machine 2 45 where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ y := if (RowTrack.read y).1 then ⟨1,y,.left⟩ else ⟨0,y,.left⟩

abbrev search := follow current RowSeek.machine
abbrev retry := follow FirstAtom.toZero (follow PrefixCursor.machine LabelControl.machine)
abbrev machine := (follow search (RowTrack.lift retry)).flip

variable (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (ys : Strip)

theorem locate (i : Fin x.states.val) :
    let s := layer x j ys
    Call current (address x i a) s (a.val+1) true ((RowLookup.first x i : Int)-1) s := by
  let v := RowLookup.first x i
  have p := RowMotion.left (M := current) (s := layer x j ys) (p := 0) v a.val rfl (by
    intro k l u
    have cap : v+a.val < cut x (i.val+1) := (inside x i a).2
    have e := between x i k l (by omega)
    simp [current,layer,RowTrack.tape,RowTrack.unpack,e])
  have z := RowMotion.step current (layer x j ys) v 0 1 .left rfl (by
    simp [current,layer,RowTrack.tape,RowTrack.unpack,(marked x v).2 ⟨i,rfl⟩])
  rw [show (v : Int)+Motion.left.offset = v-1 by simp [Motion.offset]; omega] at z
  rw [show (address x i a : Int) = (v : Int)+a.val from Int.natCast_add ..]
  exact ⟨1,join p z,rfl⟩

theorem prev (h : Here x j a) (i l : Fin x.states.val) (e : l.val+1 = i.val) :
    let s := layer x j ys
    ∃ t ≤ (encodeGame x).length+1, Call machine (address x i a) s t true
      (RowLookup.first x l) s := by
  have b := hit x j a ys h l
  rw [e,← atRow] at b
  have p := pass (locate x j a ys i) b
  have z := RowMotion.flip (fail (RowTrack.lift retry) p)
  have size := (source x i a).1
  change RowLookup.first x i + a.val < _ at size
  exact ⟨_,by omega,z⟩

def budget (N : Nat) := 2*N+8+8*(N+2)^2+((N+1)*(4*N+7)+2*N+2)

theorem done (h : Here x j a) (good : ∀ y ∈ ys, Good y) :
    let s := layer x j ys
    let i := address x (zero x) a
    ∃ t ≤ budget (encodeGame x).length, Call machine i s t false i s := by
  have p := pass (locate x j a ys (zero x)) (RowEnds.miss x j a ys h)
  obtain ⟨t,l,g⟩ := enter x j a ys h good
  have z := pass (FirstAtom.cross _) (pass g (RowLookup.seek x j a (zero x) h ys))
  have r := RowMotion.flip (pass p (RowTrack.call (marks x) z))
  have cap := WidthCheck.quadratic (encodeGame x).length
  have le := RowLookup.bound x j a (zero x) h
  have size := (source x (zero x) a).1
  change RowLookup.first x (zero x) + a.val < _ at size
  exact ⟨_,by unfold budget; omega,r⟩

end ATL.Complexity.RowPrevious
