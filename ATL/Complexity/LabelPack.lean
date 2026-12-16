import ATL.Complexity.LabelPackRow

/-! A charged row dispatch binds one existing vector. Return
publishes the running address and increments the source number. -/
namespace ATL.Complexity.LabelPack
open WordPath LabelPackRow
open IndexMemory (Bank)
variable {q p : Nat} (v : Vector (Vector Bool p) q) (old : Bank)

inductive State (q : Nat) where
  | load (i j : Nat) (b : Bank)
  | row (s : Fin q) (r : WordISA.State PC)
  | done (j : Nat) (b : Bank)

def tick : State q → State q
  | .load i j b =>
    if h : i < q then .row ⟨i,h⟩ (start v ⟨i,h⟩ j b) else .done j b
  | .row i r =>
    if (cpu p).halt r then .load (i.val+1) r.f.h r.m.tmp
    else .row i ((cpu p).tick r)
  | z => z

def legal (p B : Nat) : State q → Prop
  | .load i j _ => i ≤ q ∧ q ≤ B ∧ p ≤ B ∧ j ≤ B
  | .row i r => i.val+1 ≤ B ∧
      (if (cpu p).halt r then r.f.h ≤ B else (cpu p).legal B r)
  | _ => False

def machine : Machine (State q) :=
  ⟨tick v,legal p,fun r => match r with | .done .. => true | _ => false⟩

local notation "A" => machine v
local notation "B" => limit q p

theorem call (i : Fin q) : PathEmbedding.Embeds (cpu p) A (B) (B) (State.row i) where
  live _ _ := rfl
  legal _ e h := by
    refine ⟨by have := i.isLt; unfold limit; omega,?_⟩
    simp only [e,Bool.false_eq_true,if_false]
    exact h
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem single (i : Fin q) :
    Path A (B) (.load i.val (i.val*p) (written v old (i.val*p))) (5*p+3)
      (.load (i.val+1) ((i.val+1)*p) (written v old ((i.val+1)*p))) := by
  obtain ⟨u,h⟩ := loop v old i p (Nat.le_refl _)
  have w := PathEmbedding.liftPath (call v i) h
  have sm := i.isLt
  have l := Nat.mul_le_mul_right p sm
  rw [Nat.succ_mul i.val] at l ⊢
  have z : p ≤ B := by unfold limit; omega
  refine .step rfl ⟨Nat.le_of_lt sm,by unfold limit; omega,z,by unfold limit; omega⟩ ?_
  simp only [machine,tick,dif_pos sm,Fin.eta]
  refine join (m := 2) w (.step rfl ⟨by unfold limit; omega,?_⟩ ?_)
  · change p ≤ B ∧ p ≤ B
    exact ⟨z,z⟩
  · simp only [tick,cpu,WordISA.machine,atTest,code,WordISA.tick,WordISA.val,WordISA.File.get,
      Nat.lt_irrefl,if_false,Bool.false_eq_true]
    exact .step rfl ⟨by unfold limit; omega,show i.val*p+p ≤ B by unfold limit; omega⟩ (.refl _)

end ATL.Complexity.LabelPack
