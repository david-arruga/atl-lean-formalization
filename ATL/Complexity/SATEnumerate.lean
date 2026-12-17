import ATL.Complexity.SATCounterLayout

/-! Composition from binary input. The unconditional specialization
visits every mask and leaves the table unchanged. It does not evaluate
local rules. A supplied consumer adds its cost on every mask. -/
namespace ATL.Complexity.SATEnumerate
open Encoding SATCanvas SATCounterLayout SATTableCounter DecisionLink DecisionSeq

def prepare := TrackProduct.lift (TrackProduct.plain 16 SATStamp.size) SATCompileRows.machine
def machine {m : Nat} (M : Machine m space) :=
  convert (follow prepare (SATTableLoop.machine M))

def budget (b c : Nat) := 2112*(b+5)^7 + 2^(4*b)*(c+2*b+9)

theorem capacity (x : FormulaInput) : dim x ≤ 4*(encodeFormula x).length := by
  apply Nat.le_trans (SATRetain.size x).2
  apply Nat.mul_le_mul_left
  rw [encodeFormula_length]
  have := nodes_le_payload x.tree (indexWidth x.atoms)
  omega

variable {m : Nat} (M : Machine m space) (C : Nat → Nat)
  (update : FormulaInput → Ink → Word → Ink)

def Consumer := ∀ x : FormulaInput, 0 < x.players →
  SATTableLoop.Visits x M (C (encodeFormula x).length) (update x)

def result (x : FormulaInput) :=
  physical (frame x (SATMaskTrace.zero (dim x))
    ((SATChoices.masks (dim x)).foldl (update x) SATLayout.clear))

theorem run (visit : Consumer M C update) (w : Word) :
    ∃ t ≤ budget w.length (C w.length), ∃ i v,
      Call (machine M) 0 (Machine.initialTape w) t (SATInput.parse w).isSome i v ∧
      ∀ x, SATInput.parse w = some x → i = -3 ∧ v = result update x := by
  obtain ⟨t,le,i,v,path,post⟩ := SATCompileRows.run w
  have cap := Nat.le_trans le (SATCompileRows.bound _)
  have a : Call prepare 0 (board (Machine.initialTape w) SATLayout.clear) t
      (SATInput.parse w).isSome i (board v SATLayout.clear) :=
    TrackProduct.call (TrackProduct.plain 16 SATStamp.size) SATLayout.clear path
  have begin := SATCounterLayout.initialTape w
  cases h : SATInput.parse w with
  | none =>
    rw [h] at a
    have p := SATCounterLayout.call (fail (SATTableLoop.machine M) a)
    rw [begin] at p
    exact ⟨_,Nat.le_trans cap (Nat.le_add_right ..),_,_,p,by simp⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x h
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp h
    rw [h] at a
    obtain ⟨u,hu,rest⟩ := SATTableLoop.enumerate x M _ _ (visit x pos)
    have bound := Nat.le_trans (Nat.le_trans (Nat.le_succ u) hu)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (capacity x)))
    unfold start at rest
    have p := SATCounterLayout.call (pass a rest)
    rw [begin] at p
    exact ⟨_,Nat.add_le_add cap bound,_,_,p,by simp [result]⟩

def idle := machine (stop space true)

theorem complete (w : Word) :
    ∃ t ≤ budget w.length 0, idle.FirstHalt w t (SATInput.parse w).isSome ∧
      ∀ x, SATInput.parse w = some x →
        let c := idle.run w t
        c.head = -3 ∧ c.tape = physical (start x) := by
  obtain ⟨t,le,i,v,path,post⟩ := run (stop space true) (fun _ => 0) (fun _ a _ => a)
    (fun _ _ _ _ _ => ⟨0,Nat.le_refl _,stopped _ _ true⟩) w
  obtain ⟨halt,head,tape⟩ := DecisionLink.initial path
  refine ⟨t,le,halt,?_⟩
  intro x hx
  obtain ⟨rfl,rfl⟩ := post x hx
  have same (ws : List Word) : ws.foldl (fun (y : Ink) _ => y) SATLayout.clear =
      SATLayout.clear := by
    induction ws <;> simp_all only [List.foldl_nil,List.foldl_cons]
  rw [result,same,SATTableCounter.initial] at tape
  exact ⟨head,tape⟩

end ATL.Complexity.SATEnumerate
