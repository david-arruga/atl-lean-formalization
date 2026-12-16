import ATL.Complexity.ReportTrip

/-! Exact cost from source distance. Successive round trips grow by two
ticks as the source moves left. No numeric counter is part of the control. -/
namespace ATL.Complexity.ReportLoop
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  ReportSource ReportShuttle
variable (x : GameInput) (s : Fin x.states.val) (i : Nat)
  (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "T" => ReportShuttle.state x s r st
local notation "P" => marks i none
local notation "N" => List.length (encodeGame x)

local notation "Len" => List.length (RegionTape.cells (r :: st))

def time (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (2*(m+3)-2*n-1)+time m n

theorem sum (m n : Nat) (le : n ≤ m) :
    time m n+n*n = 2*(m+3)*n := by
  induction n with
  | zero => simp [time]
  | succ n ih =>
    have h := ih (by omega)
    rw [time,Nat.succ_mul n (n+1),Nat.mul_succ n n,Nat.mul_succ (2*(m+3)) n]
    omega

theorem step (n : Nat) (lt : n < Q) :
    Path machine ⟨4,L+((n+1 : Nat) : Int)-1,T (n+1) P⟩ (2*(Len+3)-2*n-1)
      ⟨4,L+n-1,T n P⟩ := by
  let b := atS r ⟨n,lt⟩
  have a := ReportTrip.pickup x s i r st n b lt rfl
  have u := ReportTrip.travel x s i r st n b lt
  have g := ReportTrip.seek x s i r st n b lt
  have z := ReportTrip.deposit x s i r st n b lt rfl
  have f := ReportTrip.back x s i r st n lt
  have p := join (join (join (join a u) g) z) f
  have l := gap x r st
  rw [show L+((n+1 : Nat) : Int)-1 = L+n by omega,
    show 2*(Len+3)-2*n-1 = 1+((-3-(L+n+1)).toNat+2)+(-1-dst Q n).toNat+1+
      ((dst Q n-1-(L+n)).toNat+1) by
        unfold dst ReportSource.start RegionTape.origin at *; omega]
  exact p

theorem loop (n : Nat) (le : n ≤ Q) :
    Path machine ⟨4,L+n-1,T n P⟩ (time Len n) ⟨4,L-1,T 0 P⟩ := by
  induction n with
  | zero => simp [time]; exact .refl _
  | succ n ih => exact join (step x s i r st n le) (ih (by omega))

theorem leave :
    Path machine ⟨4,L-1,T 0 P⟩ (1+((i : Int)-L).toNat+1) ⟨13,i,T 0 QueryTransport.blank⟩ := by
  have g := gap x r st
  have a := InputCursor.unchanged (M := machine) (s := T 0 P) (i := L-1)
    (p := 4) (q := 12) (m := .right) rfl rfl (by simp [machine,source,vacant])
  rw [show L-1+Motion.right.offset = L by simp [Motion.offset]] at a
  have b : Path machine ⟨12,L,T 0 P⟩ ((i : Int)-L).toNat ⟨12,i,T 0 P⟩ := by
    apply ascend _ _ (by omega) rfl
    intro k _ u
    simp [machine,flag,marks,show k ≠ i by omega]
  have z : Path machine ⟨12,i,T 0 P⟩ 1 ⟨13,(i : Int)+Motion.stay.offset,T 0 QueryTransport.blank⟩ := by
    apply ReportEntry.change x s r st 12 13 .stay 0 P QueryTransport.blank i rfl
    · simp [machine,flag,marks,QueryTransport.blank]
    · intro k ne; simp [marks,ne,QueryTransport.blank]
  rw [show (i : Int)+Motion.stay.offset = i by simp [Motion.offset]] at z
  exact join (join a b) z

def cost (i m q : Nat) := 2*i+2*m+q+11+time m q

theorem call (h : i < N) :
    Call machine i (T Q QueryTransport.blank) (cost i Len Q) true i
      (StagedPredecessor.input x s r (r :: st)) := by
  have a := ReportEntry.descendStack x s i r st h
  have b := ReportEntry.bottom x s i r st
  have c := ReportEntry.turn x s i r st
  have d := loop x s i r st Q (by omega)
  have e := leave x s i r st
  have t := join (join (join (join a b) c) d) e
  rw [finished,show i+4+(Len+1)+(Q+1)+time Len Q+(1+((i : Int)-L).toNat+1) = cost i Len Q by
    unfold cost ReportSource.start RegionTape.origin; omega] at t
  exact ⟨13,t,rfl⟩

end ATL.Complexity.ReportLoop
