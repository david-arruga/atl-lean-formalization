import ATL.Complexity.PaintRound

/-! Read one bit on the first track, then dispatch to the chosen
writer. The sweep result controls continuation. -/
namespace ATL.Complexity.PaintLink
open Encoding PairCell PaintCell DecisionLink TickPath

variable {n a : Nat} (F : Bool → Machine n a)

def branch := BitDispatch.sum (F false) (F true)

theorem embed (b : Bool) : Embeds (F b) (branch F) (BooleanLink.side b) := by
  intro x live
  have e : ¬ n+x.control.val < n := by omega
  cases b <;> simp [Machine.tick,rename,branch,BitDispatch.sum,BooleanLink.side,right,
    BitDispatch.low,live,e,retarget]

theorem result (b : Bool) (q : Fin n) :
    (branch F).answer (BooleanLink.side b q) = (F b).answer q := by
  cases b <;> simp [branch,BitDispatch.sum,BooleanLink.side,right,BitDispatch.low,
    show ¬ n+q.val < n by omega]

variable {m : Nat} {M : Machine m a} {i j k : Int} {s v w : Tape a} {t u : Nat} {b c : Bool}

def choose (M : Machine m a) := link M (branch F) (fun b => BooleanLink.side b (F b).start)

theorem call (p : Call M i s t b j v) (q : Call (F b) j v u c k w) :
    Call (choose F M) i s (t+u) c k w := by
  obtain ⟨r,h,e⟩ := q
  exact dispatch (K := fun x => BooleanLink.side x (F x).start) p (transfer (embed F b) h)
    (by rw [result,e])

theorem lift (du : Bool) (f g : Bits) (y : Tape 3) (lo top cut : Int)
    {x z : Tape 3} (p : Call WheelControl.machine top x t b top z) :
    Call (PairLift.lift false WheelControl.machine) top (overlay du f g y lo top cut x)
      t b top (overlay du f g y lo top cut z) := by
  let flag : Bits := fun j => if y j = WidthPass.zero ∧ lo < j ∧ j ≤ top ∧ cut < j then g j else f j
  let track : Tape 3 := fun j => if y j = WidthPass.zero ∧ lo < j ∧ j ≤ top then
    (if cut < j then mark (!du) else mark du) else y j
  have eq (s : Tape 3) : overlay du f g y lo top cut s = PairLift.joined false flag track s := by
    funext j
    simp only [overlay,PairLift.joined,PairLift.put,flag,track,Bool.false_eq_true,if_false]
    split <;> split <;> (try split) <;> first | rfl | grind
  rw [eq,eq]
  exact PairLift.call false flag track p

end ATL.Complexity.PaintLink
