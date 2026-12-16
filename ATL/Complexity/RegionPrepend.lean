import ATL.Complexity.BufferTrip

/-! Find the top frame separator, move left across the completed suffix
and append one answer at its left boundary. False occupies a full slot. -/
namespace ATL.Complexity.RegionPrepend
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion RegionBuffer
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

variable (u : Vector Bool x.states.val) (v : Inner)
local notation "S" => suffix x r st u

def insert (b : Bool) : Machine 3 width where
  start := 0
  answer p := if p == 2 then some true else none
  transition p z :=
    if p == 0 then
      if src (inner z) == RegionTape.sep then ⟨1,z,.left⟩ else ⟨0,z,.right⟩
    else if ink z == .blank then ⟨2,pack (.input b : Symbol 1) (inner z),.right⟩
      else ⟨1,z,.left⟩

abbrev machine (b : Bool) := DecisionSeq.follow BufferTrip.enter
  (DecisionSeq.follow (insert b) BufferTrip.home)

variable (n : Nat)
local notation "V" => tape (mark i (S (n+1))) v

theorem turn (hv : On x r st v) (b : Bool) :
    Path (insert b) ⟨0,L,V⟩ (Q+1) ⟨1,L+Q-1,V⟩ := by
  have a : Path (insert b) ⟨0,L,V⟩ Q ⟨0,L+Q,V⟩ := by
    apply TransportMotion.right _ _ rfl
    intro k l f
    let j := (k-L).toNat
    have e := ReportSource.bit x r st j (by unfold j; omega)
    rw [show L+j = k by unfold j; omega] at e
    simp [insert,inner,tape,unpack,hv k,e,RegionTape.sep]
  refine join a ?_
  apply InputCursor.unchanged (m := .left) rfl rfl
  simp [insert,inner,tape,unpack,hv (L+Q),ReportSource.separator]

theorem place (lt : n < Q) (hv : On x r st v) :
    Call (insert u[n]) L (V) (Q+1+(Q-1-n)+1) true (L+n+1) (tape (mark i (S n)) v) := by
  have g := ReportSource.gap x r st
  have a := turn x i r st u v n hv u[n]
  have z : Path (insert u[n]) ⟨1,L+Q-1,V⟩ ((L+Q-1-(L+n)).toNat) ⟨1,L+n,V⟩ := by
    apply descend _ _ (by omega) rfl
    intro k l f
    have h := filled x r st u (n+1) k (by omega) (by omega)
    simp [insert,ink,tape,unpack,mark,show k ≠ i by omega,h]
  have b : Path (insert u[n]) ⟨1,L+n,V⟩ 1 ⟨2,L+n+1,tape (mark i (S n)) v⟩ := by
    apply write (m := .right) rfl
    · simp [insert,ink,inner,tape,unpack,mark,show L+n ≠ i by omega,free,value x r st u n lt]
    · intro k ne
      simp only [tape,mark,RegionBuffer.next x r st u n k ne]
  rw [show (L+Q-1-(L+n)).toNat = Q-1-n by omega] at z
  exact ⟨2,join (join a z) b,rfl⟩

def cost (i d q n : Nat) := 2*(i+d+3)+2*(q-n)+3

theorem call (lt : n < Q) (h : i < N) (hv : On x r st v) :
    Call (machine u[n]) i (tape (S (n+1)) v) (cost i D Q n) true i (tape (S n) v) := by
  have g := ReportSource.gap x r st
  have p := BufferTrip.reach x i r st v h hv (S (n+1))
  have b := BufferTrip.back i v (L+n+1) (by omega) (S n)
    (nonnegative x r st u n i (by omega)) (unmarked x r st u n)
  have f := DecisionSeq.pass p (DecisionSeq.pass (place x i r st u v n lt hv) b)
  rw [show i+D+5+(Q+1+(Q-1-n)+1+(((i : Int)-(L+n+1)).toNat+1)) = cost i D Q n by
    unfold cost ReportSource.start RegionTape.origin at *; omega] at f
  exact f

end ATL.Complexity.RegionPrepend
