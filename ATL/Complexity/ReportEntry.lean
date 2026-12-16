import ATL.Complexity.ReportShuttle

/-! Enter from the operator, cross the entire occupied stack and
turn at the first separator. The index tape determines every turn. -/
namespace ATL.Complexity.ReportEntry
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  ReportSource ReportShuttle
variable (x : GameInput) (s : Fin x.states.val) (i : Nat)
  (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "T" => ReportShuttle.state x s r st
local notation "P" => marks i none
local notation "N" => List.length (encodeGame x)

theorem change (a b : State) (m : Motion) (n : Nat) (p v : Tape 72) (j : Int)
    (live : machine.answer a = none)
    (cmd : machine.transition a (T n p j) = ⟨b,WordStage.set (T n p j) (v j),m⟩)
    (rest : ∀ k, k ≠ j → v k = p k) :
    Path machine ⟨a,j,T n p⟩ 1 ⟨b,j+m.offset,T n v⟩ := by
  apply write live
  · rw [cmd,mark]; rfl
  · intro k ne
    simp only [state,PinEntry.board,tape,rest k ne]

theorem descendStack (h : i < N) :
    Path machine ⟨0,i,T Q QueryTransport.blank⟩ (i+4) ⟨2,-4,T Q P⟩ := by
  have a : Path machine ⟨0,i,T Q QueryTransport.blank⟩ 1 ⟨1,(i : Int)-1,T Q P⟩ := by
    apply change x s r st 0 1 .left Q QueryTransport.blank P i rfl
    · simp [machine,marks]
    · intro k ne; simp [marks,ne,QueryTransport.blank]
  have b : Path machine ⟨1,(i : Int)-1,T Q P⟩ (((i : Int)-1- -3).toNat) ⟨1,-3,T Q P⟩ := by
    apply descend _ _ (by omega) rfl
    intro k l u
    simp [machine,source,dense x r st k l (by omega)]
  have c : Path machine ⟨1,-3,T Q P⟩ 1 ⟨2,-4,T Q P⟩ := by
    apply InputCursor.unchanged (m := .left) rfl rfl
    simp [machine,source,delimiter]
  rw [show i+4 = 1+((i : Int)-1- -3).toNat+1 by omega]
  exact join (join a b) c

theorem bottom :
    Path machine ⟨2,-4,T Q P⟩ ((RegionTape.cells (r :: st)).length+1) ⟨3,L,T Q P⟩ := by
  have g := gap x r st
  have p : Path machine ⟨2,-4,T Q P⟩ ((-4-(L-1)).toNat) ⟨2,L-1,T Q P⟩ := by
    apply descend _ _ (by omega) rfl
    intro k l u
    have ne : RegionTape.layout x (r :: st) k ≠ .blank :=
      CellSweep.occupied _ _ _ (show L ≤ k by omega) (by omega)
    simp [machine,source,ne]
  have a := InputCursor.unchanged (M := machine) (s := T Q P) (i := L-1)
    (p := 2) (q := 3) (m := .right) rfl rfl (by simp [machine,source,vacant])
  rw [show L-1+Motion.right.offset = L by simp [Motion.offset]] at a
  rw [show (-4-(L-1)).toNat = (RegionTape.cells (r :: st)).length by
    unfold ReportSource.start RegionTape.origin; omega] at p
  exact join p a

theorem turn :
    Path machine ⟨3,L,T Q P⟩ (Q+1) ⟨4,L+Q-1,T Q P⟩ := by
  have a : Path machine ⟨3,L,T Q P⟩ Q ⟨3,L+Q,T Q P⟩ := by
    apply TransportMotion.right _ _ rfl
    intro k l u
    let n := (k-L).toNat
    have e := bit x r st n (by unfold n; omega)
    rw [show L+n = k by unfold n; omega] at e
    simp [machine,source,e,RegionTape.sep]
  refine join a ?_
  apply InputCursor.unchanged (m := .left) rfl rfl
  simp [machine,source,separator]

end ATL.Complexity.ReportEntry
