import ATL.Complexity.SATQueryTape

/-! Compare a legal source variant with a selected variant at the
cursor. The source may have been discarded as a duplicate. -/
namespace ATL.Complexity.SATQueryCell
open Encoding SATPins SATTracks SATRoute DecisionLink DecisionSeq SATSite SATVirtual SATReadRows
open SATCanvas SATQueryTape

def Valid (x : FormulaInput) (e : Entry) :=
  Mark x e.addr ∧ e.kind ∈ kinds (source x e.addr)

def trial (k l : Kind) : Program :=
  ⟨_,follow (keep (write .right true .stay)) (BooleanLink.machine (fun b _ => !b)
    (SATDispatch.choose (origin .left) (origin .right) k l).2 SATTrial.cleanup)⟩

def branch (k l : Kind) (use : Bool) :=
  let M := lift (trial k l).2
  if use then M else { M with answer := fun _ => some true }

def test (k l : Kind) : Proc := ⟨_,PaintLink.choose (branch k l) (probe l)⟩
def price (n : Nat) := SATEntryTest.bound n + 2*n+10

variable {x : FormulaInput} {e : Entry} {p : Pins} {j : Nat}
local notation "B" => List.length (encodeFormula x)

theorem compare (pos : 0 < x.players) (h : Valid x e)
    (left : p .left = some e.addr) (free : p .right = none)
    (l : Kind) (m : Mark x j) (ok : l ∈ kinds (source x j)) :
    let s := box p empty (SATIndex.result x)
    ∃ t ≤ SATEntryTest.bound B+2*B+9, Call (trial e.kind l).2 j s t
      (!(key x e == key x ⟨j,l⟩)) j s := by
  obtain ⟨_,u⟩ := atMark h.1
  obtain ⟨_,v⟩ := atMark m
  have le := Nat.le_trans (Nat.le_add_right j 3) (Nat.le_trans v.bounds.1 v.bounds.2)
  let q := update p .right (some j)
  have a := keeping empty (SATTrial.put x p .right j free)
  have hu := h.2
  rw [u.word] at hu
  rw [v.word] at ok
  have d := SATDispatch.dispatch pos
    (start (p := q) (k := .left) (show q .left = some e.addr from left) u.1)
    (start (p := q) (k := .right) rfl v.1) u v hu ok
  rw [SATEntryTest.clock,← u.word,← v.word] at d
  obtain ⟨_,ht,i,hi,path⟩ := d j le
  have last := SATClear.remove x q .right i j hi rfl
  rw [show update q .right none = p by
    funext k; cases k <;> first | rfl | exact free.symm] at last
  exact ⟨_,by omega,pass a (BooleanLink.call (fun b _ => !b) path (keeping empty last))⟩

def miss (x : FormulaInput) (a : Ink) (e : Entry) (j : Nat) (l : Kind) :=
  !(decide (l ∈ SATPacked.active (output x) a j) && (key x e == key x ⟨j,l⟩))

theorem single (a : Ink) (pos : 0 < x.players) (h : Valid x e)
    (left : p .left = some e.addr) (free : p .right = none) (j : Nat) (l : Kind) :
    ∃ t ≤ price B, Call (test e.kind l).2 j (stack x a p) t (miss x a e j l) j (stack x a p) := by
  have b := SATQueryTape.test x a p j l
  by_cases sel : l ∈ SATPacked.active (output x) a j
  · rw [decide_eq_true sel] at b
    obtain ⟨m,ok⟩ := SATPacked.legal x sel
    obtain ⟨_,le,path⟩ := compare pos h left free l m ok
    rw [miss,decide_eq_true sel,Bool.true_and]
    exact ⟨_,by unfold price; omega,PaintLink.call (branch e.kind l) b (SATQueryTape.call x a path)⟩
  · rw [decide_eq_false sel] at b
    have skip : Call (branch e.kind l false) j (stack x a p) 0 true j (stack x a p) :=
      ⟨_,.refl _,rfl⟩
    rw [miss,decide_eq_false sel]
    exact ⟨_,by unfold price; omega,PaintLink.call (branch e.kind l) b skip⟩

end ATL.Complexity.SATQueryCell
