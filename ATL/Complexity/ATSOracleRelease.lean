import ATL.Complexity.ATSOracleLayers
import ATL.Complexity.ATSOracleCost
import ATL.Model.FiniteClock
import ATL.Game.Release

/-! MC-011. A separate typed operation for strategic Release uses
exactly q predecessor batches. This does not add a constructor to
the six-constructor listed word or identify Release with the dual
of a complementary coalition's Until on concurrent games. -/
namespace ATL.Complexity.ATSOracle
open Encoding FiniteClock

section Finite
variable {A : Type} {q : Nat} (G : Game A (Fin q)) (C : A → Prop) (P T : Fin q → Prop)

theorem release_stable :
    releaseLayer G C P T q = releaseLayer G C P T (q+1) := by
  let L := releaseLayer G C P T
  have down (n : Nat) (s : Fin q) : L (n+1) s → L n s := by
    induction n generalizing s with
    | zero => exact fun h => h.1
    | succ n ih => exact fun h => ⟨h.1,h.2.imp_right (G.cpre_mono C ih)⟩
  let outside (n : Nat) (s : Fin q) := ¬ L n s
  have restore (n : Nat) (h : outside n = outside (n+1)) : L n = L (n+1) := by
    funext s
    apply propext
    exact ⟨fun a => Classical.byContradiction (fun b =>
      ((Iff.of_eq (congrFun h s)).mpr b) a),down n s⟩
  apply restore
  apply finiteLayer_stable outside (fun n s h v => h (down n s v))
  intro n h
  exact congrArg (fun (u : Fin q → Prop) s => ¬ (T s ∧ (P s ∨ G.cpre C u s))) (restore n h)

theorem release_iff :
    releaseLayer G C P T q = G.release C P T := by
  funext s
  apply propext
  constructor
  · apply G.release_of_postfixed C P T (releaseLayer G C P T q)
    exact fun t h => Eq.mp (congrFun (release_stable G C P T) t) h
  · have each (n : Nat) (t : Fin q) :
        G.release C P T t → releaseLayer G C P T n t := by
      induction n generalizing t with
      | zero => exact fun h => (G.release_postfixed h).1
      | succ n ih =>
        intro h
        have v := G.release_postfixed h
        exact ⟨v.1,v.2.imp_right (G.cpre_mono C ih)⟩
    exact each q s

end Finite

variable (x : Source) (ok : x.Valid) (ask : Ask x) (h : Exact x ok ask)
    (c : Team x) (p t : Region x)

def release := rounds x ask c (.release p t) t x.states.val

theorem read_release (a : Region x) :
    InputFormula.members (combine x (.release p t) a) =
      fun s => InputFormula.members t s ∧ (InputFormula.members p s ∨ InputFormula.members a s) := by
  funext s
  simp [combine,InputFormula.members]

include h in
theorem release_correct :
    InputFormula.members (release x ask c p t).out =
      (model x ok).release (InputFormula.members c)
        (InputFormula.members p) (InputFormula.members t) := by
  rw [← release_iff]
  have stages (n : Nat) :
      InputFormula.members (rounds x ask c (.release p t) t n).out =
        releaseLayer (model x ok).toGame (InputFormula.members c)
          (InputFormula.members p) (InputFormula.members t) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [rounds,read_release,batch_correct x ok ask _ _ h,ih,releaseLayer]
  exact stages _

theorem release_price :
    (release x ask c p t).calls = x.states.val^2 ∧
    (release x ask c p t).work = 1+x.states.val * roundWork x := by
  simp only [release,rounds_calls,rounds_work,Nat.pow_two,and_self]

end ATL.Complexity.ATSOracle
