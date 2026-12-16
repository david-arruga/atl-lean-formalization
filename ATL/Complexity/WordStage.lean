import ATL.Complexity.IndexedQuery

/-! Stage the game directly from the persistent indexed word.
The last bit of the adjacent nonempty report identifies cell minus one.
A temporary pin records the operator during the sweep. -/
namespace ATL.Complexity.WordStage
open Encoding DecisionLink TickPath TrackProduct TransportMotion PinEntry QueryTransport
  QueryView RegionPass

abbrev Cell := Symbol alphabet
def original (z : Cell) := (BitTrack.read (RowTrack.read (read 45 total z).1).2).2
def inner (z : Cell) := read width 72 (read 45 total z).2
def seen (z : Cell) := (FieldCell.read (read 864 3 (inner z).1).1).2
def set (z : Cell) (v : Symbol 72) : Cell := pack (read 45 total z).1 (pack (inner z).1 v)
def copy (z : Cell) : Cell :=
  let p := read 864 3 (inner z).1
  let a := (FieldCell.read p.1).1
  let x : Symbol 21 := match original z with | .input b => .input b | _ => .blank
  pack (read 45 total z).1 (pack (pack (FieldCell.pack a x) p.2) (inner z).2)

def machine : Machine 5 alphabet where
  start := 0
  answer p := if p == 4 then some true else none
  transition p z :=
    if p == 0 then ⟨1,set z (.input true),.left⟩
    else if p == 1 then
      if seen z == .blank then ⟨1,z,.left⟩ else ⟨2,z,.right⟩
    else if p == 2 then
      if original z == .blank then ⟨3,z,.left⟩ else ⟨2,copy z,.right⟩
    else if (inner z).2 == .input true then ⟨4,set z .blank,.stay⟩ else ⟨3,z,.left⟩

variable (x : GameInput) (s : Fin x.states.val) (i : Nat)
  (r : Report x.states.val) (st : List (Report x.states.val))
local notation "W" => encodeGame x
local notation "N" => List.length (W)
local notation "Z" => IndexedAtom.layoutAt x st

def layer (cut : Int) : Tape 864 := fun j =>
  let p := FieldCell.read (DistanceStream.input x s r j)
  FieldCell.pack p.1 (if j < cut then p.2 else .blank)

def stage (cut : Int) (p : Option Int) := board Z
  (tape (layer x s r cut) (QueryCleanup.emptyMarks x s))
  (fun j => if p = some j then .input true else .blank)

local notation "T" => stage x s r st
local notation "P" => some (i : Int)

theorem data (cut : Int) (p : Option Int) (j : Nat) :
    original (T cut p j) = Machine.initialTape W j := by
  simp only [original,stage,board,tape,unpack,IndexedAtom.layoutAt,RowTrack.tape,
    RowTrack.unpack,RegionTape.layout,RegionTape.keep _ _ _ (by omega : -3 ≤ (j : Int)),
    ProgramMarks.unchanged]

theorem start :
    Path machine ⟨0,i,T 0 none⟩ 1 ⟨1,(i : Int)-1,T 0 P⟩ := by
  apply write (m := .left) rfl
  · simp [machine,set,stage,board,inner,tape,unpack]
  · intro j ne
    simp [stage,board,tape,Ne.symm ne]

theorem left :
    Path machine ⟨1,(i : Int)-1,T 0 P⟩ (i+1) ⟨2,0,T 0 P⟩ := by
  have p : Path machine ⟨1,(i : Int)-1,T 0 P⟩ i ⟨1,-1,T 0 P⟩ := by
    rw [show (i : Int)-1 = -1+i by omega]
    apply TransportMotion.left _ _ rfl
    intro k l _
    simp [machine,seen,inner,stage,board,tape,unpack,layer,FieldCell.unpack,show ¬ k < 0 by omega]
  have h : seen (T 0 P (-1)) ≠ .blank := by
    have := x.states.property
    simp only [seen,inner,stage,board,tape,unpack,layer,FieldCell.unpack,
      DistanceStream.input,DistanceTape.view,FieldCell.tape,HitField.source]
    rw [if_pos (by decide),if_pos (by decide),dif_pos (by unfold HitField.top; omega)]
    exact nofun
  have u := InputCursor.unchanged (M := machine) (s := T 0 P) (i := -1) (p := 1) (q := 2)
    (m := .right) rfl rfl (by simp [machine,h])
  exact join p u

theorem sweep (n : Nat) (le : n ≤ N) :
    Path machine ⟨2,0,T 0 P⟩ n ⟨2,n,T n P⟩ := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have u : Path machine ⟨2,n,T n P⟩ 1 ⟨2,(n : Int)+Motion.right.offset,T (n+1 : Nat) P⟩ := by
      apply write rfl
      · have d : original (T n P n) = .input (W)[n] :=
          (data x s r st n P n).trans (Machine.initialTape_get _ _ le)
        simp only [machine,copy,d]
        simp [inner,stage,board,tape,unpack,layer,FieldCell.unpack,DistanceStream.input,
          DistanceTape.view,FieldCell.tape,HitField.source,Machine.initialTape_get _ _ le,show ¬ (n : Int) < 0 by omega,show (n : Int) < n+1 by omega]
      · intro j ne
        simp only [stage,board,tape,layer,show j < ((n+1 : Nat) : Int) ↔ j < n by omega]
    rw [Int.natCast_succ]
    exact join (ih (by omega)) u

theorem finish (h : i < N) :
    Path machine ⟨2,N,T N P⟩ (N-i+1) ⟨4,i,T N none⟩ := by
  have b : original (T N P N) = .blank := by
    rw [data,Machine.initialTape_blank _ _ (.inr (by omega))]
  have a := InputCursor.unchanged (M := machine) (s := T N P) (i := N) (p := 2) (q := 3)
    (m := .left) rfl rfl (by simp [machine,b])
  have g : Path machine ⟨3,(N : Int)+Motion.left.offset,T N P⟩
      (((N : Int)+Motion.left.offset-i).toNat) ⟨3,i,T N P⟩ := by
    apply descend _ _ (by simp [Motion.offset]; omega) rfl
    intro j l _
    simp [machine,inner,stage,board,tape,unpack,show (i : Int) ≠ j by omega]
  have z : Path machine ⟨3,i,T N P⟩ 1 ⟨4,(i : Int)+Motion.stay.offset,T N none⟩ := by
    apply write rfl
    · simp [machine,inner,stage,board,tape,unpack,set]
    · intro j ne
      simp [stage,board,tape,Ne.symm ne]
  rw [show (i : Int)+Motion.stay.offset = i by simp [Motion.offset]] at z
  rw [show N-i+1 = 1+((N : Int)+Motion.left.offset-i).toNat+1 by simp [Motion.offset]; omega]
  exact join (join a g) z

theorem ready : T N none = IndexedQuery.input x s r st := by
  have eq : layer x s r N = DistanceStream.input x s r := by
    funext j
    simp only [layer,DistanceStream.input,DistanceTape.view,FieldCell.tape,FieldCell.unpack]
    by_cases h : j < N
    · rw [if_pos h]
    · have z : HitField.source W r j = .blank := by
        rw [HitField.source,if_neg (by omega),Machine.initialTape_blank _ _ (.inr (by omega))]
      rw [if_neg h,z]
  rw [stage,eq]; rfl

theorem call (h : i < N) :
    Call machine i (T 0 none) (2*N+3) true i (IndexedQuery.input x s r st) := by
  have g := join (join (join (start x s i r st) (left x s i r st))
    (sweep x s i r st N (by omega))) (finish x s i r st h)
  rw [ready,show 1+(i+1)+N+(N-i+1) = 2*N+3 by omega] at g
  exact ⟨4,g,rfl⟩

end ATL.Complexity.WordStage
