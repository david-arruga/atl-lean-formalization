import ATL.Complexity.FrozenGate

/-! Consume exactly the first fresh cell and test the following separator.
Both outcomes retain the two saved operands. -/
namespace ATL.Complexity.FrozenClock
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

open FrozenTrack FrozenMap
variable (a : Tape 21) (g t : Report x.states.val) (n : Nat)

open FrozenGate

def scan : Machine 4 width where
  start := 0
  answer p := if p == 2 then some false else if p == 3 then some true else none
  transition p z :=
    if p == 0 then
      if fresh (shadow z) then
        ⟨1,pack (freeze (first (shadow z)) (second (shadow z)) false) (active z),.right⟩
      else ⟨0,z,.right⟩
    else ⟨if source z == RegionTape.sep then 2 else 3,z,.stay⟩

abbrev machine := DecisionSeq.follow (lift view BufferTrip.enter)
  (BooleanLink.machine (fun b _ => b) scan (lift view BufferTrip.home))

local notation "A" => store x st a g t
local notation "V" => pin x i (r :: st)
local notation "W" => tape (A n) (V)
local notation "Z" => tape (A (n+1)) (V)

theorem atIndex (j : Fin Q) : A n (L+j.val) = saved g t n j := by
  rw [origin]; exact atBit st a _ j

theorem spend (lt : n < Q) :
    Path scan ⟨0,L,W⟩ (n+1) ⟨1,L+↑(n+1 : Nat),Z⟩ := by
  have p : Path scan ⟨0,L,W⟩ n ⟨0,L+n,W⟩ := by
    apply TransportMotion.right L n rfl
    intro k l u
    let j : Fin Q := ⟨(k-L).toNat,by omega⟩
    have d : ¬ n ≤ j.val := by change ¬ n ≤ (k-L).toNat; omega
    rw [← show L+j.val = k by unfold j; simp; omega]
    have e : fresh (shadow (W (L+j.val))) = false := by
      simp only [shadow,tape,unpack,atIndex x r,saved,(fields _ _ _).2.2,decide_eq_false d]
    simp only [scan,e,if_true,reduceCtorEq,if_false,beq_self_eq_true]
  rw [show L+↑(n+1 : Nat) = L+n+Motion.right.offset by simp [Motion.offset]; omega]
  apply join p
  apply write rfl
  · have e := atIndex x r st a g t n ⟨n,lt⟩
    have f := atIndex x r st a g t (n+1) ⟨n,lt⟩
    simp [show ¬ n+1 ≤ n by omega,scan,shadow,tape,active,unpack,e,f,saved,(fields _ _ _).1,
      (fields _ _ _).2.1,(fields _ _ _).2.2]
  · intro j ne
    rw [origin] at ne
    simp only [tape,store,layer]
    split
    · simp only [saved,show n+1 ≤ (j-left st).toNat ↔ n ≤ (j-left st).toNat by omega]
    · rfl

theorem call (h : i < N) (lt : n < Q) :
    Call machine i (tape (A n) (RegionSweep.layout x (r :: st))) (2*i+2*D+10)
      (decide (n+1 < Q)) i (tape (A (n+1)) (RegionSweep.layout x (r :: st))) := by
  let j := L+↑(n+1 : Nat)
  have b := ReportSource.gap x r st
  have p := spend x i r st a g t n lt
  have q : Call scan L W (n+1+1) (decide (n+1 < Q)) j Z := by
    by_cases u : n+1 < Q
    · refine ⟨3,join p ?_,by simp [scan,u]⟩
      rw [show (⟨3,j,Z⟩ : Config 4 width) = ⟨3,j+Motion.stay.offset,Z⟩ by simp [Motion.offset]]
      apply InputCursor.unchanged rfl rfl
      simp only [scan,src,ReportSource.bit x r st _ u]; rfl
    · have e : n+1 = Q := by omega
      refine ⟨2,join p ?_,by simp [scan,u]⟩
      rw [show (⟨2,j,Z⟩ : Config 4 width) = ⟨2,j+Motion.stay.offset,Z⟩ by simp [Motion.offset]]
      apply InputCursor.unchanged rfl rfl
      simp [scan,e,src,ReportSource.separator]
  have z := DecisionSeq.pass (enter x i r st (A n) h)
    (BooleanLink.call (fun b _ => b) q (leave x i r st (A (n+1)) j (by unfold j; omega)))
  rw [show i+D+5+(n+1+1+(((i : Int)-j).toNat+1)) = 2*i+2*D+10 by
    unfold j ReportSource.start RegionTape.origin at *; omega] at z
  exact z

end ATL.Complexity.FrozenClock
