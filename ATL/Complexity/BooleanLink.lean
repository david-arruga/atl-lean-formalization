import ATL.Complexity.WheelIndex
import ATL.Complexity.BitDispatch

/-! Always execute both calls, retaining the first result in a
finite choice of two copies of the second control. -/
namespace ATL.Complexity.BooleanLink
open DecisionLink TickPath

variable {n m a : Nat} (op : Bool → Bool → Bool) (M : Machine n a) (N : Machine m a)

def copy (b : Bool) : Machine m a :=
  { N with answer := fun q => (N.answer q).map (op b) }

def second := BitDispatch.sum (copy op N false) (copy op N true)
def side (b : Bool) (q : Fin m) : Fin (m+m) :=
  if b then right m q else BitDispatch.low m q

def machine := link M (second op N) (fun b => side b N.start)

theorem embed (b : Bool) : Embeds N (second op N) (side b) := by
  intro x live
  have e : ¬ m+x.control.val < m := by omega
  cases b <;> simp [Machine.tick,rename,second,BitDispatch.sum,side,copy,right,
    BitDispatch.low,live,e,retarget]

theorem result (b : Bool) (q : Fin m) :
    (second op N).answer (side b q) = (N.answer q).map (op b) := by
  cases b <;> simp [second,BitDispatch.sum,side,copy,right,BitDispatch.low,
    show ¬ m+q.val < m by omega]

variable {M N} {i j k : Int} {s v w : Tape a} {t u : Nat} {b c : Bool}

theorem call (p : Call M i s t b j v) (q : Call N j v u c k w) :
    Call (machine op M N) i s (t+u) (op b c) k w := by
  obtain ⟨r,h,e⟩ := q
  exact dispatch (K := fun x => side x N.start) p (transfer (embed op N b) h)
    (by rw [result,e]; rfl)

end ATL.Complexity.BooleanLink
