import ATL.Complexity.ReportQuery

/-! The retained report and word form one dense interval on the work
layer. Clearing it restores the original indexed tape with blank work. -/
namespace ATL.Complexity.WorkReset
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard
variable (x : GameInput) (s : Fin x.states.val) (i : Nat) (st : List (Report x.states.val))
local notation "A" => WordAddress.start x s
local notation "B" => FieldDirectory.finish (GameStream.row true x s)
local notation "H" => ReadoutPrefix.pos x
local notation "R" => ReadoutPrefix.limit x
local notation "N" => List.length (encodeGame x)
local notation "G" => WindowAddress.base x s

open WordStage
def clean := tape (IndexedAtom.layoutAt x st) (fun _ => (.blank : Symbol total))
def erase (z : Symbol alphabet) := pack (read 45 total z).1 (.blank : Symbol total)

def machine : Machine 3 alphabet where
  start := 0
  answer p := if p == 2 then some true else none
  transition p z :=
    if p == 0 then
      if seen z == .blank then ⟨1,z,.left⟩ else ⟨0,z,.right⟩
    else if seen z == .blank then ⟨2,z,.stay⟩ else ⟨1,erase z,.left⟩

variable (r : Report x.states.val)
local notation "V" => IndexedQuery.output x s r st
local notation "L" => HitField.top x.states.val
def stage (k : Int) : Tape alphabet := fun j => if k < j then clean x st j else V j

theorem data (j : Int) : seen (V j) = HitField.source (encodeGame x) r j := by
  simp only [seen,inner,IndexedQuery.output,InstructionQuery.output,QueryTransport.store,
    QueryCleanup.result,QueryCleanup.bare,tape,unpack,FieldCell.tape,FieldCell.unpack]

theorem dense (j : Int) (l : L ≤ j) (u : j < N) : seen (V j) ≠ .blank := by
  rw [data,HitField.source]
  split
  · rw [dif_pos (by unfold HitField.top at *; omega)]; exact nofun
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
    rw [Machine.initialTape_get _ _ (by omega)]
    exact nofun

theorem outside (h : i ∈ ProgramIndex.startsAt x) (j : Int) (l : j < L ∨ N ≤ j) :
    V j = clean x st j := by
  obtain ⟨_,_,_,a,b,c⟩ := BoundaryPositions.order x s i h
  have g : 0 ≤ G ∧ G < A := by
    rw [DirectoryFields.guardPos]
    have := x.atoms.property
    have := BoundaryPositions.address x s
    omega
  unfold HitField.top at l
  have z : HitField.source (encodeGame x) r j = .blank := by
    rw [HitField.source]
    split
    · rw [dif_neg (by unfold HitField.top; omega)]
    · rw [Machine.initialTape_blank _ _ (.inr (by omega))]
  have e : QueryCleanup.emptyMarks x s j = .blank := by
    simp [QueryCleanup.emptyMarks,MenuWindow.layout,show j ≠ G by omega,
      show j ≠ A by omega,Machine.initialTape]
  have t : ResponseShift.tag (GameStream.row true x s) j = .plain := by
    rw [ResponseShift.tag,if_neg (show j ≠ (GameStream.row true x s).start from (show j ≠ A by omega)),if_neg (by omega)]
  simp only [IndexedQuery.output,InstructionQuery.output,QueryTransport.store,
    QueryCleanup.result,QueryCleanup.bare,tape,FieldCell.tape,t,e,z,clean,blank]
  rfl

theorem down (n : Nat) (le : L+n ≤ N) :
    Path machine ⟨1,L+n-1,stage x s st r (L+n-1)⟩ n
      ⟨1,L-1,stage x s st r (L-1)⟩ := by
  induction n with
  | zero => simp; exact .refl _
  | succ n ih =>
    let j := L+n
    have b := dense x s st r j (by unfold j; omega) (by unfold j; omega)
    have p : Path machine ⟨1,j,stage x s st r j⟩ 1
        ⟨1,j-1,stage x s st r (j-1)⟩ := by
      apply write (m := .left) rfl
      · simp [machine,stage,b,show j-1 < j by omega]
        simp only [erase,IndexedQuery.stack,clean,tape]
      · intro k ne
        simp only [stage,show j-1 < k ↔ j < k by omega]
    rw [show L+((n+1 : Nat) : Int)-1 = j by unfold j; omega]
    simpa only [Nat.add_comm 1 n] using join p (ih (by omega))

theorem call (h : i ∈ ProgramIndex.startsAt x) :
    Call machine A V (N-A+1+(N+x.states.val)+1) true (L-1) (clean x st) := by
  obtain ⟨_,_,_,a,b,c⟩ := BoundaryPositions.order x s i h
  have t : L ≤ 0 := by unfold HitField.top; omega
  have p : Path machine ⟨0,A,V⟩ ((N : Int)-A).toNat ⟨0,N,V⟩ := by
    apply ascend _ _ (by omega) rfl
    intro k l u
    simp [machine,dense x s st r k (by omega) u]
  rw [show ((N : Int)-A).toNat = N-A by omega] at p
  have g : Path machine ⟨0,N,V⟩ 1 ⟨1,(N : Int)-1,V⟩ := by
    apply InputCursor.unchanged (m := .left) rfl rfl
    have e : seen (V N) = .blank := by
      rw [outside x s i st r h _ (.inr (by omega))]; simp only [seen,inner,clean,tape,unpack]; rfl
    simp [machine,e]
  have z := down x s st r (N+x.states.val) (by unfold HitField.top; omega)
  have f : stage x s st r ((N : Int)-1) = V := by
    funext j
    rw [stage]
    split
    · exact (outside x s i st r h _ (.inr (by omega))).symm
    · rfl
  have e : stage x s st r (L-1) = clean x st := by
    funext j
    rw [stage]
    split
    · rfl
    · exact outside x s i st r h _ (.inl (by omega))
  rw [show L+((N+x.states.val : Nat) : Int)-1 = (N : Int)-1 by unfold HitField.top; omega,f,e] at z
  have y : Path machine ⟨1,L-1,clean x st⟩ 1 ⟨2,L-1+Motion.stay.offset,clean x st⟩ := by
    apply InputCursor.unchanged rfl rfl
    have q : seen (clean x st (L-1)) = .blank := by simp only [seen,inner,clean,tape,unpack]; rfl
    simp [machine,q]
  rw [show L-1+Motion.stay.offset = L-1 by simp [Motion.offset]] at y
  exact ⟨2,join (join (join p g) z) y,rfl⟩

end ATL.Complexity.WorkReset
