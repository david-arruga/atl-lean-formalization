import ATL.Encoding.RelationStackVM

/-! Termination of the postfix evaluator on arbitrary instruction bits.
The rank pays for transitions on truncated instructions. A right-stack
bit pays for its return to the left, and an output bit for reversal. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity Forward Stack VM

def rank : VM.PC → Nat
  | .done | .fault => 0
  | .fetch => 1
  | .lit | .push _ | .restore | .reverse => 2
  | .pop .. | .erase | .seek => 3
  | .tag3 | .gate => 4
  | .tag2 => 5
  | .tag => 6

def fuel (s : VM.State) :=
  6*s.data.menu.length + s.data.left.length + 2*s.data.right.length +
    2*s.data.out.length + rank s.pc

theorem decreases (s : VM.State) (live : VM.prog.final s.pc = false) :
    fuel (Local.step VM.prog s) < fuel s := by
  obtain ⟨pc,a⟩ := s
  change VM.prog.final pc = false at live
  simp only [Local.step,live,Bool.false_eq_true,if_false,fuel]
  cases pc with
  | done | fault => contradiction
  | fetch | tag | tag2 | tag3 =>
    cases h : a.menu with
    | nil => simp [prog,VM.rule,top,h,skip,idle,uniform,applyOps,update,rank] <;> omega
    | cons b l => cases b <;>
        simp [prog,VM.rule,top,h,skip,idle,uniform,applyOps,update,rank] <;> omega
  | seek =>
    cases h : a.menu with
    | nil => cases g : a.left <;>
        simp [prog,VM.rule,top,h,g,idle,uniform,applyOps,update,rank] <;> omega
    | cons b l => cases b <;> cases g : a.left <;>
        simp [prog,VM.rule,top,h,g,skip,idle,uniform,applyOps,update,rank] <;> omega
  | restore =>
    cases h : a.right <;> simp [prog,VM.rule,top,h,idle,uniform,applyOps,update,rank] <;> omega
  | reverse =>
    cases h : a.out <;> simp [prog,VM.rule,top,h,idle,uniform,applyOps,update,rank] <;> omega
  | erase =>
    cases h : a.left <;> simp [prog,VM.rule,top,h,idle,uniform,applyOps,update,rank] <;> omega
  | lit | gate | pop | push =>
    simp [prog,VM.rule,top,skip,idle,uniform,applyOps,update,rank] <;> omega

theorem terminates (s : VM.State) :
    ∃ d ≤ fuel s, VM.prog.final (VM.run d s).pc = true ∧
      ∀ j, j < d → VM.prog.final (VM.run j s).pc = false := by
  induction n : fuel s using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases e : VM.prog.final s.pc with
    | true => exact ⟨0,Nat.zero_le _,e,fun _ h => by omega⟩
    | false =>
      have lt := decreases s e
      rw [n] at lt
      obtain ⟨d,h,last,live⟩ := ih _ lt _ rfl
      refine ⟨d+1,by omega,last,?_⟩
      intro j hj
      cases j with
      | zero => exact e
      | succ j => exact live j (by omega)

def boot (w : Word) : VM.State := ⟨.fetch,startBank w⟩

def result (w : Word) :=
  bit (Stack.top (VM.run (6*w.length+1) (boot w)).data)

theorem total (w : Word) :
    ∃ t ≤ 64*(w.length+2)^2, evaluator.FirstHalt w t (result w) := by
  obtain ⟨d,le,last,live⟩ := terminates (boot w)
  change d ≤ 6*w.length+0+2*0+2*0+1 at le
  have path := local_first VM.prog bit .fetch (boot w) d last live
  have exactTime : evaluator.FirstHalt w (DoubleSweep.cost w.length (d+1))
      (bit (Stack.top (VM.run d (boot w)).data)) := by
    apply halt _ _ _ (aligned VM.prog bit .fetch)
    rw [start_eq]
    exact path
  have eq := Local.extend VM.prog (x := boot w) (m := d) rfl last
    (show d ≤ 6*w.length+1 by omega)
  unfold result VM.run
  rw [eq]
  refine ⟨_,?_,exactTime⟩
  have h := Nat.mul_le_mul (show d+1 ≤ 8*(w.length+2) by omega)
    (show 2*w.length+(d+1)+1 ≤ 8*(w.length+2) by omega)
  rw [Nat.pow_two,show 64 = 8*8 by decide,Nat.mul_mul_mul_comm]
  exact h

theorem postfix_inP : InP (fun w => result w = true) := by
  apply InP.of_bound (T := fun n => 64*(n+2)^2) _ 64 2 (fun _ => Nat.le_refl _)
  refine ⟨_,_,evaluator,fun w => ?_⟩
  obtain ⟨t,h,f⟩ := total w
  exact ⟨t,h,_,f,Iff.rfl⟩

theorem generated (z : Instance) (back : Bool) :
    result (VM.code z back) = VM.decision z back ∧
    clock z back ≤ 64*((VM.code z back).length+2)^2 := by
  obtain ⟨t,le,h⟩ := total (VM.code z back)
  obtain ⟨eq,ans⟩ := evaluator.firstHalt_unique h (evaluate z back)
  exact ⟨ans,eq ▸ le⟩

theorem generated_iff (z : Instance) (back : Bool) (ok : legal z) :
    result (VM.code z back) = true ↔ Related z back ok := by
  rw [(generated z back).1,VM.semantic z back ok]

end ATL.Encoding.Listed.Relation.StackSweep
