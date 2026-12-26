import ATL.Complexity.ATSOracleInvoice
import ATL.Complexity.ATSOracleRelease
import ATL.Encoding.ListedRaw

namespace ATL.Complexity.ATSOracle.Tests
open Encoding Listed

/- Every complete move reaches zero. The first player's raw proposal
also contains one, so ignoring the second player would be wrong. -/
private def real : Ask Raw.x := fun _ t _ => t[0]

private theorem real_exact : Exact Raw.x Raw.valid real := by
  intro c t s
  change t[0] = true ↔ Raw.P.toModel.cpre _ _ s
  constructor
  · intro h
    refine ⟨fun _ _ => (0 : Fin 1),fun j _ => ?_⟩
    change InputFormula.members t (Raw.P.resolve s j)
    rw [Raw.real s j]
    exact h
  · rintro ⟨v,h⟩
    obtain ⟨j,e⟩ := Raw.P.toModel.exists_completion _ s v
    have d := h j e
    change InputFormula.members t (Raw.P.resolve s j) at d
    rw [Raw.real s j] at d
    exact d

private def p : Tree Raw.x := .atom (0 : Fin 1)
private def c : Team Raw.x := #v[true,false]
private def all : Team Raw.x := #v[true,true]
private def empty : Team Raw.x := #v[false,false]
private def test (f : Tree Raw.x) := evaluate Raw.x real f
private def nested : Tree Raw.x := .until c (.neg p) (.always all (.next empty p))
private def left : Region Raw.x := #v[true,false]
private def right : Region Raw.x := #v[false,true]
private def zero : Region Raw.x := #v[false,false]
private def full : Region Raw.x := #v[true,true]

#guard (run Raw.x real).out == full
#guard (run Raw.x real).calls == 2
#guard (test p).out == left
#guard (test p).calls == 0
#guard (test (.neg p)).out == right
#guard (test (.disj (.neg p) p)).out == full
#guard (test (.next all (.neg p))).out == zero
#guard (test (.next empty p)).out == full
#guard (test (.always c p)).out == left
#guard (test (.always empty (.neg p))).out == zero
#guard (test (.until c (.neg p) p)).out == full
#guard (test (.until c p (.neg p))).out == right
#guard (test nested).out == full
#guard (test nested).calls == 10
#guard (test (.disj nested nested)).calls == 20
#guard (release Raw.x real c left right).out == zero
#guard (release Raw.x real c right right).out == right
#guard (release Raw.x real c zero full).out == full
#guard (release Raw.x real c full zero).out == zero
#guard (release Raw.x real c full zero).calls == 4
#guard (run Raw.x real).work == 139
#guard (test nested).work == 590
#guard (release Raw.x real c left right).work == 177

example : ATSOnWords.Holds (Wire.encode Raw.x) :=
  (run_correct Raw.x Raw.valid real real_exact).mp (by decide)

example : Raw.P.toModel.release (InputFormula.members c)
    (InputFormula.members right) (InputFormula.members right) 1 := by
  have h := release_correct Raw.x Raw.valid real real_exact c right right
  exact Eq.mp (congrFun h (1 : Fin 2)) (by unfold InputFormula.members; decide)

/- The first until round receives the atomic mask. Its computed
answers change the target for both requests in the second round. -/
private def two : Listed.Source := {Raw.x with formula := .until c (.neg p) p}
private def priced : Service two :=
  fun _ t s => (t[0],(if t[1] then 7 else 3)+s.val)

#guard (observe two priced).out == full
#guard (observe two priced).log.map (fun e => e.state.val) == [0,1,0,1]
#guard (observe two priced).log.map Event.target == [left,left,full,full]
#guard (observe two priced).log.map (fun e => e.receipt.2) == [3,4,7,8]
#guard (observe two priced).log.length == (run two (view two priced)).calls
#guard invoice two priced == 22
#guard total two priced == 299

example : total two priced ≤ 64*(size two+1)^4+(size two)^3*8 := by
  apply total_bound
  intro _ t s
  have b : s.val < 2 := s.isLt
  unfold priced
  split <;> omega

end ATL.Complexity.ATSOracle.Tests
