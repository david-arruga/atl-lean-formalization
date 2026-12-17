import ATL.Complexity.SATSibling

/-! Local operands are addressed relative to the original node.
A spare pin saves the parent while membership uses the other two. -/
namespace ATL.Complexity.SATLocalRead
open Encoding SATPins SATTracks SATCanvas SATVirtual SATSite SATQueryTape SATQueryLogic
open SATIntervals SATQuerySweep DecisionLink DecisionSeq

def here (k : Kind) := SATMembership.machine k
def anchor (i : Nat) := update empty .firstEnd (some i)
def route (second : Bool) :=
  let first := SATRoute.down (SATRoute.origin .firstEnd)
  if second then SATRoute.finish first else first

def visit (second : Bool) : Proc :=
  ⟨_,follow (lift (keep (write .firstEnd true .stay)))
    (follow (lift (route second).2)
      (BooleanLink.machine (fun b _ => b) (here .plain).2
        (lift (keep (SATClear.erase .firstEnd)))))⟩

def tag (w : Word) : Proc :=
  ⟨_,follow (lift (keep (write .firstEnd true .stay)))
    (BooleanLink.machine (fun b _ => b) (lift (SATLiteral.literal w).2)
      (lift (keep (SATClear.erase .firstEnd))))⟩

def price (n : Nat) := SATMembership.budget n + SATEnd.budget n + 5*n+19
def home (x : FormulaInput) (a : Ink) := stack x a empty
def has (x : FormulaInput) (a : Ink) := SATRowScan.found (words x a)

variable {x : FormulaInput} {i j : Nat} {f : InputFormula x.players x.atoms}
local notation "B" => List.length (encodeFormula x)

theorem query (a : Ink) (pos : 0 < x.players) (u : At x i f) (k : Kind)
    (legal : k ∈ kinds (payload f)) :
    Tests (here k) i (home x a) (has x a (render x.players (payload f) k)) (price B) := by
  have h : SATQueryCell.Valid x ⟨i,k⟩ := ⟨u.1,by simpa [u.word] using legal⟩
  have t := SATMembership.call (p := empty) a pos h rfl rfl
  simp only [key,u.word] at t
  exact t.raise (by unfold price; omega)

theorem header (a : Ink) (u : At x i f) (w : Word) (len : w.length = 3) :
    Tests (tag w) i (home x a) ((payload f).take 3 == w) (price B) := by
  have begin := SATQueryTape.call x a (keeping empty (SATTrial.put x empty .firstEnd i rfl))
  have cap := Nat.le_trans u.bounds.1 u.bounds.2
  obtain ⟨_,ht,l,hl,path⟩ := SATLiteral.check x (anchor i) w i (by rw [len]; exact cap)
  have last := SATClear.remove x (anchor i) .firstEnd l i hl rfl
  rw [show update (anchor i) .firstEnd none = empty by funext k; cases k <;> rfl] at last
  have lo : 3 ≤ SATIntervals.stop x.players x.atoms (encodeFormula x) i - i :=
    Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact u.bounds.1)
  rw [len] at ht path
  rw [← u.word,source,slice,List.take_take,Nat.min_eq_left lo]
  exact ⟨_,by unfold price; omega,pass begin (BooleanLink.call (fun b _ => b)
    (SATQueryTape.call x a path) (SATQueryTape.call x a (keeping empty last)))⟩

theorem child (a : Ink) (pos : 0 < x.players) (m : Mark x i) (gap : Gap x i j)
    (second : Bool) (u : At x (if second then SATLocate.endpoint x j else j) f) :
    Tests (visit second) i (home x a) (has x a (payload f)) (price B) := by
  let l := if second then SATLocate.endpoint x j else j
  have start := SATRoute.start (p := anchor i) (k := .firstEnd) rfl m
  have d := start.child gap
  have hits : SATRoute.Hits x (anchor i) (route second) l
      (2*B+7+(B+1)+SATEnd.budget B) := by
    cases second with
    | true => exact d.endpoint pos gap.2.1
    | false =>
      refine ⟨d.1,?_⟩
      intro q z hz
      obtain ⟨_,le,p⟩ := d.2 q z hz
      exact ⟨_,Nat.le_trans le (Nat.le_add_right ..),p⟩
  have begin := SATQueryTape.call x a (keeping empty (SATTrial.put x empty .firstEnd i rfl))
  have le := start.1
  obtain ⟨_,ht,path⟩ := hits.2 empty i le
  have good : SATQueryCell.Valid x ⟨l,.plain⟩ := ⟨u.1,by unfold kinds; split <;> simp⟩
  obtain ⟨_,hv,v⟩ := SATMembership.call (p := anchor i) a pos good rfl rfl
  have last := SATClear.remove x (anchor i) .firstEnd l i hits.1 rfl
  rw [show update (anchor i) .firstEnd none = empty by funext k; cases k <;> rfl] at last
  rw [← u.word]
  have low := hits.1
  exact ⟨_,by unfold price; omega,pass begin (pass (SATQueryTape.call x a path)
    (BooleanLink.call (fun b _ => b) v (SATQueryTape.call x a (keeping empty last))))⟩

end ATL.Complexity.SATLocalRead
