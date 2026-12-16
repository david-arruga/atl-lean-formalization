import ATL.Complexity.ReportEntry

/-! A trip turns at the persistent delimiter, crosses two header cells,
and writes the first unoccupied slot while moving left. -/
namespace ATL.Complexity.ReportTrip
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  ReportSource ReportShuttle
variable (x : GameInput) (s : Fin x.states.val) (i : Nat)
  (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "T" => ReportShuttle.state x s r st
local notation "P" => marks i none
local notation "N" => List.length (encodeGame x)

variable (n : Nat) (b : Bool)
local notation "J" => (L+n)
local notation "D" => dst Q n
local notation "C" => marks i (some (J))
local notation "V" => T (n+1) (C)

theorem pickup (lt : n < Q) (e : atS r ⟨n,lt⟩ = b) :
    Path machine ⟨4,J,T (n+1) P⟩ 1 ⟨carry b,J+1,V⟩ := by
  have g := gap x r st
  apply ReportEntry.change x s r st 4 (carry b) .right (n+1) P (C) (J) rfl
  · cases b <;> simp [machine,source,bit x r st n lt,e,marks] <;> rfl
  · intro j ne; simp [marks,Ne.symm ne]

theorem travel (lt : n < Q) :
    Path machine ⟨carry b,J+1,V⟩ ((-3-(J+1)).toNat+2) ⟨fill b,-1,V⟩ := by
  have g := gap x r st
  have a : Path machine ⟨carry b,J+1,V⟩ ((-3-(J+1)).toNat) ⟨carry b,-3,V⟩ := by
    apply ascend _ _ (by omega)
    · cases b <;> rfl
    intro k l u
    have ne : RegionTape.layout x (r :: st) k ≠ .blank :=
      CellSweep.occupied _ _ _ (show L ≤ k by omega) u
    cases b <;> simp [machine,source,ne,carry]
  have z : Path machine ⟨carry b,-3,V⟩ 1 ⟨skip b,-2,V⟩ := by
    apply InputCursor.unchanged (m := .right) _ rfl
    · cases b <;> simp [machine,source,delimiter,carry,skip]
    · cases b <;> rfl
  have y : Path machine ⟨skip b,-2,V⟩ 1 ⟨fill b,-1,V⟩ := by
    cases b <;> exact InputCursor.unchanged (m := .right) rfl rfl rfl
  exact join a (join z y)

theorem seek (lt : n < Q) :
    Path machine ⟨fill b,-1,V⟩ ((-1-D).toNat) ⟨fill b,D,V⟩ := by
  apply descend _ _ (by unfold dst; omega)
  · cases b <;> rfl
  intro k l u
  let j := (k+Q).toNat
  have h : j < Q := by unfold j; unfold dst at l; omega
  have e := target x r j h
  rw [show dst Q j = k by unfold dst j; unfold dst at l; omega] at e
  have eq : payload x r (n+1) k = payload x r j k := by
    rw [payload,payload,if_pos (by unfold dst at *; omega),if_pos (by unfold dst j at *; omega)]
  cases b <;> simp [machine,fill,value,eq,e]

theorem deposit (lt : n < Q) (e : atS r ⟨n,lt⟩ = b) :
    Path machine ⟨fill b,D,V⟩ 1 ⟨11,D-1,T n (C)⟩ := by
  apply write (m := .left)
  · cases b <;> rfl
  · have z : payload x r (n+1) (D) = .blank := by
      rw [payload,if_neg (by unfold dst; omega)]
    have t := (target x r n lt).trans (congrArg Symbol.input e)
    cases b <;> simp [machine,fill,WordStage.seen,z,ReportShuttle.put,WordStage.inner,state,PinEntry.board,
      tape,unpack,FieldCell.tape,FieldCell.unpack,t]
  · intro k ne
    have h : dst Q (n+1) ≤ k ↔ dst Q n ≤ k := by unfold dst at *; omega
    simp only [state,PinEntry.board,tape,FieldCell.tape,payload,h]

theorem back (lt : n < Q) :
    Path machine ⟨11,D-1,T n (C)⟩ ((D-1-(J)).toNat+1) ⟨4,J-1,T n P⟩ := by
  have g := gap x r st
  have a : Path machine ⟨11,D-1,T n (C)⟩ ((D-1-(J)).toNat) ⟨11,J,T n (C)⟩ := by
    apply descend _ _ (by unfold dst; omega) rfl
    intro k l _
    have h : marks i (some (J)) k ≠ .input false := by
      simp [marks,show J ≠ k by omega]; split <;> nofun
    simp [machine,flag,h]
  refine join a ?_
  apply ReportEntry.change x s r st 11 4 .left n (C) P (J) rfl
  · simp [machine,flag,marks,show J ≠ i by omega]
  · intro k ne; simp [marks,Ne.symm ne]

end ATL.Complexity.ReportTrip
