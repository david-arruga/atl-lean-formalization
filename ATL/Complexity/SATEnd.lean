import ATL.Complexity.SATBoundary
import ATL.Complexity.SATScan

/-! An endpoint query starts at a marked constructor on the prepared
tape. Its caller supplies the cursor, and both tracks are restored. -/
namespace ATL.Complexity.SATEnd
open Encoding Block Instructions OpPositions DecisionLink SATIndex SATIntervals

abbrev machine := BitTrack.lift SATScan.reader

def budget (b : Nat) := 42*(b+5)^5

theorem call (x : FormulaInput) (pos : 0 < x.players) (i : Nat)
    (m : (BitTrack.read (result x i)).1 = true) :
    let w := encodeFormula x
    ∃ t ≤ budget w.length,
      Call machine i (result x) t true (stop x.players x.atoms w i) (result x) := by
  let k : Positive := ⟨x.players,pos⟩
  let p : Positive := ⟨x.atoms,x.atoms_pos⟩
  let w := encodeFormula x
  let g := (putTree x.tree []).take (i-(data x).length)
  let a := TokenCall.headWord k p g []
  obtain ⟨j,hj,e⟩ := (SATMarks.marked_iff x i).mp m
  have eq : i = j := by omega
  subst j
  have lo := ((ordered (data x).length (code x.tree)).2 i hj).1
  obtain ⟨f,_,h,_⟩ := SATIntervals.marked x i m
  obtain ⟨lt,le,_,_⟩ := exact_slice h
  obtain ⟨⟨y,r⟩,read,ef⟩ := Option.map_eq_some_iff.mp h
  change y = f at ef
  subst y
  have hi : i ≤ w.length := Nat.le_trans (Nat.le_of_lt lt) le
  have prefixEq : a = AuxHeader.aux ++ w.take i := by
    have d : QueryReader.lead k p g = data x ++ g := by
      simp [QueryReader.lead,positive,k,p,data,← putHeader_append]
    rw [show a = AuxHeader.aux ++ QueryReader.lead k p g from QueryReader.augmented ..,d]
    unfold w
    rw [SATIndex.split,List.take_append,List.take_of_length_le lo]
  have len : a.length = 2+i := by
    rw [prefixEq,List.length_append,List.length_take_of_le hi]
    rfl
  have full : a ++ putTree f r = AuxHeader.aux ++ w := by
    rw [prefixEq,List.append_assoc,← (readTree_iff ..).mp read]
    exact congrArg (AuxHeader.aux ++ ·) (List.take_append_drop i w)
  have last : stop x.players x.atoms w i = w.length-r.length := by
    unfold stop w
    rw [read]
  have tail : r.length ≤ w.length := by
    have q := congrArg List.length full
    rw [List.length_append,List.length_append,putTree_length,len,
      show AuxHeader.aux.length = 2 by rfl] at q
    omega
  obtain ⟨t,bound,⟨c,path,done⟩⟩ := SATScan.subtree k p g r f
  change TickPath.Path SATScan.reader ⟨_,a.length,Machine.initialTape (a ++ putTree f r)⟩ t
    ⟨c,((a ++ putTree f r).length-r.length : Nat),Machine.initialTape (a ++ putTree f r)⟩ at path
  rw [full,len] at path
  let ms := marks BitTrack.clear (starts (2+(data x).length) (code x.tree))
  have lifted := BitTrack.path ms path
  have tr := TapeShift.translate 2 lifted
  have size : (AuxHeader.aux ++ w).length = 2+w.length := List.length_append
  simp only [TapeShift.shift,BitTrack.image,size] at tr
  rw [show ((2+i : Nat) : Int)-2 = i by omega,
    show ((2+w.length-r.length : Nat) : Int)-2 = stop x.players x.atoms w i by omega] at tr
  change t ≤ 42*((a ++ putTree f r).length+3)^5 at bound
  rw [full,size,show 2+w.length+3 = w.length+5 by omega] at bound
  exact ⟨t,bound,c,tr,done⟩

/-- Uniform local query contract at the first successful preparation
halt. Repositioning the head between queries is a separate operation. -/
theorem prepared (w : Word) :
    ∃ t ≤ SATPrepare.budget w.length, SATPrepare.machine.FirstHalt w t
      (SATInput.parse w).isSome ∧ ∀ x, SATInput.parse w = some x →
      let s := (SATPrepare.machine.run w t).tape
      ∀ i : Nat, (BitTrack.read (s i)).1 = true →
        let b := stop x.players x.atoms w i
        i < b ∧ b ≤ w.length ∧ ((BitTrack.read (s b)).1 = true ∨ b = w.length) ∧
        ∃ d ≤ budget w.length, Call machine i s d true b s := by
  obtain ⟨t,le,halt,post⟩ := SATPrepare.complete w
  refine ⟨t,le,halt,?_⟩
  intro x hx
  obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp hx
  dsimp only
  rw [(post x hx).2]
  intro i m
  obtain ⟨lt,last⟩ := SATBoundary.endpoint x i m
  obtain ⟨_,_,h,_⟩ := SATIntervals.marked x i m
  exact ⟨lt,(exact_slice h).2.1,last,call x pos i m⟩

end ATL.Complexity.SATEnd
