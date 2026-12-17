import ATL.Complexity.SATRoute

/-! Compare two intervals specified by four routes. Temporary marks are
removed even on rejection. The persistent pair may alias. -/
namespace ATL.Complexity.SATWindow
open SATIntervals Encoding SATPins SATTracks SATRoute DecisionLink DecisionSeq SATSite SATVirtual

def install (A : Program) (k : Key) : Program := seq A ⟨_,work (write k true .stay)⟩
def test (A D E F : Program) := seq (install A .left) (seq (install D .right)
  (seq (install E .firstEnd) (seq (install F .secondEnd)
    (seq ⟨_,work (SATSeek.seek .left)⟩ ⟨_,work SATClear.machine⟩))))

variable (x : FormulaInput) (p : Pins)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

def Tests (M : Program) (ans : Bool) (cap : Nat) : Prop :=
  ∀ u : Nat, u ≤ B → ∃ t ≤ cap, ∃ l : Nat, l ≤ B ∧
    Call M.2 u (box p empty s) t ans l (box p empty s)

variable {x p} {A D E F : Program} {i j a b c d e f : Nat}

theorem place (h : Hits x p A i c) (k : Key) (q : Pins) (free : q k = none)
    (u : Nat) (hu : u ≤ B) :
    ∃ t ≤ c+1, Call (install A k).2 u (box p q s) t true i (box p (update q k (some i)) s) := by
  obtain ⟨t,le,path⟩ := h.2 q u hu
  exact ⟨_,by omega,pass path (working p (SATTrial.put x q k i free))⟩

def cost (n c d e f : Nat) := c+d+e+f+2*n+11+SATClear.budget n

theorem compare (hi : Hits x p A i c) (hj : Hits x p D j d)
    (ha : Hits x p E a e) (hb : Hits x p F b f) (ia : i ≤ a) (jb : j ≤ b) :
    Tests x p (test A D E F)
      (SATEqual.part (encodeFormula x) i a == SATEqual.part (encodeFormula x) j b)
      (cost B c d e f) := by
  intro u hu
  let q := update empty .left (some i)
  let r := update q .right (some j)
  let z := update r .firstEnd (some a)
  obtain ⟨_,h₁,v₁⟩ := place hi .left empty rfl u hu
  obtain ⟨_,h₂,v₂⟩ := place hj .right q rfl i hi.1
  obtain ⟨_,h₃,v₃⟩ := place ha .firstEnd r rfl j hj.1
  obtain ⟨_,h₄,v₄⟩ := place hb .secondEnd z rfl a ha.1
  rw [show update z .secondEnd (some b) = SATPair.pair i j a b by funext l; cases l <;> rfl] at v₄
  have v₅ := working p (SATSeek.find x (SATPair.pair i j a b) .left b i hb.1 rfl)
  obtain ⟨_,h₆,v₆⟩ := SATClear.compare x i j a b ia jb ha.1 hb.1
  exact ⟨_,by unfold cost; have := hb.1; have := hi.1; omega,b,hb.1,
    pass v₁ (pass v₂ (pass v₃ (pass v₄ (pass v₅ (working p v₆)))))⟩

def body (A D : Program) := test A D (finish A) (finish D)

theorem bodies {g h : InputFormula x.players x.atoms} (pos : 0 < x.players)
    (hi : Hits x p A i c) (hj : Hits x p D j d) (u : At x i g) (v : At x j h) :
    Tests x p (body A D) (payload g == payload h)
      (cost B c d (c+SATEnd.budget B) (d+SATEnd.budget B)) := by
  rw [← u.word,← v.word]
  exact compare hi hj (hi.endpoint pos u.1) (hj.endpoint pos v.1)
    (by exact Nat.le_trans (Nat.le_add_right _ 3) u.bounds.1) (by exact Nat.le_trans (Nat.le_add_right _ 3) v.bounds.1)

end ATL.Complexity.SATWindow
