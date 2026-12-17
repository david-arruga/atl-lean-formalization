import ATL.Complexity.SATDigitOffset

/-! Compute the address of a threshold inside a selected player's
field. Each instruction adds either m or j to the scratch length. -/
namespace ATL.Complexity.SATDigitAddress
open DecisionLink DecisionSeq SATProfileStrip SATDigitLayout SATDigitOffset

def offset (m j : Nat) (ops : List Bool) :=
  (ops.map fun b => if b then m else j).sum
def execute : List Bool → Σ q, Machine q E
  | [] => ⟨_,stop E true⟩
  | b :: bs => ⟨_,follow (extend b).2 (execute bs).2⟩
def price (m j l : Nat) : List Bool → Nat
  | [] => 0
  | b :: bs =>
    let k := if b then m else j
    SATDigitOffset.cost l k + price m j (l+k) bs

def build (ops : List Bool) := follow prepare (execute ops).2
def clock (w a m j : Nat) (ops : List Bool) :=
  SATProfileBuild.cost a w + price m j (a*(w+1)+1) ops

variable (w a m j : Nat)
theorem run (ops : List Bool) (s : Strip) (ok : Symbol.blank ∉ s) :
    ∃ t ≤ price m j s.length ops, ∃ u : Strip, Symbol.blank ∉ u ∧
      u.length = s.length + offset m j ops ∧
      Call (execute ops).2 0 (args w a m j s) t true 0 (args w a m j u) := by
  induction ops generalizing s with
  | nil => exact ⟨0,Nat.le_refl _,s,ok,by simp [offset],stopped ..⟩
  | cons b bs ih =>
    let k := if b then m else j
    obtain ⟨_,ht,p⟩ := SATDigitOffset.call w a m j s ok b
    obtain ⟨_,hu,u,d,e,q⟩ := ih (s ++ bits false k) (by simp [ok,bits,List.mem_replicate])
    rw [List.length_append,show (bits false k).length = k by simp [bits]] at hu e
    exact ⟨_,Nat.add_le_add ht hu,u,d,by simpa [offset,k,Nat.add_assoc] using e,pass p q⟩

theorem call (ops : List Bool) :
    ∃ t ≤ clock w a m j ops, ∃ u : Strip, Symbol.blank ∉ u ∧
      u.length = SATProfileAddress.addr [] w a + offset m j ops ∧
      Call (build ops) 0 (args w a m j []) t true 0 (args w a m j u) := by
  obtain ⟨_,ht,p⟩ := init w a m j
  obtain ⟨_,hu,u,d,e,q⟩ := run w a m j ops _ (SATProfileReset.internal w (code w a 0))
  rw [SATProfileStrip.width] at hu e
  exact ⟨_,Nat.add_le_add ht hu,u,d,by unfold SATProfileAddress.addr; simp only [List.length_nil]; omega,
    pass p q⟩

end ATL.Complexity.SATDigitAddress
