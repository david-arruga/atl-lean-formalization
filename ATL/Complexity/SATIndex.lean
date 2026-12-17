import ATL.Complexity.SATValidation
import ATL.Complexity.ProgramMarks

/-! Return from the validated end blank to the first token. The two
negative input cells already form the extra field for the indexer. -/
namespace ATL.Complexity.SATIndex
open Encoding Block Instructions DecisionLink DecisionSeq TickPath SATHeaders SATPrefix
open BitTrack OpPositions

def rewind : Machine 3 9 where
  start := 0
  answer q := if q == 2 then some true else none
  transition q x :=
    if q == 1 && x == .blank then ⟨2,x,.right⟩ else ⟨1,x,.left⟩

private theorem back (w : Word) (i : Nat) (le : i ≤ w.length) :
    let s := Machine.initialTape w
    Path rewind ⟨1,(i : Int)-1,s⟩ (i+1) ⟨2,0,s⟩ := by
  induction i with
  | zero => exact InputCursor.unchanged (m := .right) rfl rfl rfl
  | succ i ih =>
    dsimp only
    rw [show ((i+1 : Nat) : Int)-1 = i by omega]
    have p : Path rewind ⟨1,i,Machine.initialTape w⟩ 1
        ⟨1,(i : Int)-1,Machine.initialTape w⟩ :=
      InputCursor.unchanged (m := .left) rfl (Machine.initialTape_get w i le) rfl
    rw [show i+1+1 = 1+(i+1) by omega]
    exact join p (ih (by omega))

theorem reset (w : Word) :
    Call rewind w.length (Machine.initialTape w) (w.length+2) true 0 (Machine.initialTape w) := by
  have p : Path rewind ⟨0,w.length,Machine.initialTape w⟩ 1
      ⟨1,(w.length : Int)-1,Machine.initialTape w⟩ :=
    InputCursor.unchanged (m := .left) rfl rfl rfl
  rw [show w.length+2 = 1+(w.length+1) by omega]
  exact ⟨2,join p (back w _ (Nat.le_refl _)),rfl⟩

abbrev indexer := follow (lift (follow rewind (HeaderSequence.machine 9 3))) IndexPass.scan

def data (x : FormulaInput) := putHeader x.players (putHeader x.atoms [])
def positions (x : FormulaInput) := starts (data x).length (code x.tree)
def result (x : FormulaInput) : Tape 21 := fun i =>
  tape (marks clear (starts (2+(data x).length) (code x.tree)))
    (Machine.initialTape (AuxHeader.aux ++ encodeFormula x)) (i+2)

theorem split (x : FormulaInput) : encodeFormula x = data x ++ putTree x.tree [] := by
  simp [encodeFormula,putFormula,data,← putHeader_append]

theorem time (n : Nat) :
    (n+2+2+(n+2)) + (2*(n+2)+3+(n+2)*IndexLoop.step (n+2)) ≤ 46*(n+5)^5 := by
  have high : (n+2)*IndexLoop.step (n+2) ≤ 41*(n+5)^5 := by
    have cap : IndexLoop.step (n+2) ≤ 41*(n+5)^4 := by
      have h := TreeReader.step_bound (n+2)
      rw [show n+2+3 = n+5 by omega] at h
      have : 0 < (n+5)^4 := Nat.pow_pos (by omega)
      unfold IndexLoop.step
      omega
    rw [Nat.pow_succ (n+5) 4,← Nat.mul_assoc,Nat.mul_comm (n+2)]
    exact Nat.mul_le_mul cap (by omega)
  have low : (n+5)^1 ≤ (n+5)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.pow_one] at low
  omega

theorem index (x : FormulaInput) (pos : 0 < x.players) :
    let w := encodeFormula x
    ∃ t ≤ 46*(w.length+5)^5,
      Call indexer w.length (tape clear (padded w)) t true w.length (result x) := by
  let k : Positive := ⟨x.players,pos⟩
  let p : Positive := ⟨x.atoms,x.atoms_pos⟩
  let u := TokenCall.headWord k p [] []
  let r := putTree x.tree []
  let s := u ++ r
  have eu : u = AuxHeader.aux ++ data x := by
    simp [u,QueryReader.augmented,QueryReader.lead,positive,k,p,data,← putHeader_append]
  have es : s = AuxHeader.aux ++ encodeFormula x := by
    rw [split,← List.append_assoc,← eu]
  have read : HeaderSequence.read 3 s = some r := by
    apply GameHeaders.exact_read.mpr
    exact ⟨⟨1,by decide⟩,k,p,by simp [s,u,TokenCall.headWord,FieldGap.headers,
      GameHeaders.bits,List.append_assoc]⟩
  obtain ⟨_,_,a⟩ := HeaderSequence.success (InputCursor.start 9 _) read
  rw [Int.zero_add,show s.length-r.length = u.length by simp [s]] at a
  obtain ⟨t,le,b⟩ := IndexPass.encoded k p [] x.tree
  obtain ⟨c,path,last⟩ := pass (BitTrack.call clear (pass (reset s) a)) b
  have tr := TapeShift.translate 2 path
  have len : s.length = (encodeFormula x).length+2 := by
    rw [es,List.length_append,show AuxHeader.aux.length = 2 by rfl,Nat.add_comm]
  have start : u.length = 2+(data x).length := by rw [eu]; exact List.length_append
  change t ≤ 2*s.length+3+s.length*IndexLoop.step s.length at le
  have bound := Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left
    (show u.length ≤ s.length by simp [s]) (s.length+2)) le) (by rw [len]; exact time _)
  change Path indexer (TapeShift.shift 2 ⟨_,s.length,_⟩) _
    (TapeShift.shift 2 ⟨c,s.length,tape (marks clear (starts u.length (code x.tree)))
      (Machine.initialTape s)⟩) at tr
  simp only [TapeShift.shift] at tr
  rw [show (s.length : Int)-2 = (encodeFormula x).length by omega,start,es] at tr
  rw [start,es] at bound
  exact ⟨_,bound,c,tr,last⟩

end ATL.Complexity.SATIndex
