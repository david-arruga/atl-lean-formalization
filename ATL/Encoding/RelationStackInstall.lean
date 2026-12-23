import ATL.Encoding.RelationStackLink
import ATL.Encoding.RelationStackFuel
import ATL.Encoding.RelationPipelineLoad

/-! Enter the evaluator from a reversed program on the pending stack.
Both the end-of-input test and the change of banks count as sweeps. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity Forward Stack VM

def pendingInput (b : Bool) (i : Port) : Option Bool :=
  if i.val = 10 then some b else none

def loadPlan : Plan Port := fun i => (if i.val = 0 then some 1 else none,.keep)

def installStage := before Copies.prog .send pendingInput
  (fun _ _ => ((.inl .fetch : VM.PC ⊕ Bool),loadPlan))

def loaded := chain installStage (localCode VM.prog bit .fetch)

theorem loaded_aligned : Aligned loaded := by
  intro i
  by_cases e : i.val = 10
  · right; simp [loaded,chain,installStage,before,pendingInput,e]
  · left; simp [loaded,chain,installStage,before,pendingInput,e]

theorem pending_eq (v : Word) :
    initialData loaded v = pack (Copies.st .send [] v []).data := by
  rw [← pack_unpack (initialData _ _)]
  congr 1
  simp +decide [unpack,initialData,loaded,chain,installStage,before,pendingInput,Copies.st,uniform]

theorem load_eq (w : Word) :
    apply loadPlan (pack (Copies.st .done w [] w).data) = pack (startBank w) := by
  rw [← pack_unpack (apply _ _)]
  rfl

theorem install_run (w : Word) :
    Transfer installStage .send (initialData loaded w.reverse) (w.length+1+1)
      (.inl .fetch) (pack (startBank w)) := by
  obtain ⟨_,_,last,live⟩ := duration Copies.prog (Copies.halves w)
  rw [show 2*(w.length+1)/2 = w.length+1 by omega] at last live
  have g := Copies.send w.reverse []
  simp only [MenuControl.push,List.append_nil,List.length_reverse,List.reverse_reverse] at g
  have eq : Local.run Copies.prog (w.length+1) (Copies.st .send [] w.reverse []) =
      Copies.st .done w [] w := by
    rw [Local.add,g]
    rfl
  have h := before_run Copies.prog .send pendingInput
    (fun _ _ => ((.inl .fetch : VM.PC ⊕ Bool),loadPlan)) _ _ last live
  rw [eq] at h
  rw [pending_eq,← load_eq]
  exact h

def copyCode : Numbering Copies.PC 3 where
  encode
    | .reverse => 0
    | .send => 1
    | .done => 2
  decode i := match i.val with
    | 0 => .reverse
    | 1 => .send
    | _ => .done
  decode_encode p := by cases p <;> rfl
  encode_decode i := by revert i; decide

def loader := machine loaded (copyCode.sum (pcCode.sum bitCode)) (Numbering.fin 15)

theorem loaded_first (w : Word) :
    ∃ d ≤ 7*w.length+4, First loaded loaded.start (initialData loaded w.reverse) d
      (result w) := by
  obtain ⟨d,le,last,live⟩ := terminates (StackSweep.boot w)
  change d ≤ 6*w.length+0+2*0+2*0+1 at le
  have path := local_first VM.prog bit .fetch (StackSweep.boot w) d last live
  have eq := Local.extend VM.prog (x := StackSweep.boot w) (m := d) rfl last
    (show d ≤ 6*w.length+1 by omega)
  unfold result VM.run
  rw [eq]
  exact ⟨_,by omega,transfer _ _ (install_run w) path⟩

theorem loader_total (v : Word) :
    ∃ t ≤ 100*(v.length+2)^2, loader.FirstHalt v t (result v.reverse) := by
  obtain ⟨d,le,path⟩ := loaded_first v.reverse
  rw [List.reverse_reverse] at path
  rw [List.length_reverse] at le
  refine ⟨_,?_,halt _ _ _ loaded_aligned path⟩
  have h := Nat.mul_le_mul (show d ≤ 10*(v.length+2) by omega)
    (show 2*v.length+d+1 ≤ 10*(v.length+2) by omega)
  rw [Nat.pow_two,show 100 = 10*10 by decide,Nat.mul_mul_mul_comm]
  exact h

theorem reversed_inP : InP (fun v => result v.reverse = true) := by
  apply InP.of_bound (T := fun n => 100*(n+2)^2) _ 100 2 (fun _ => Nat.le_refl _)
  refine ⟨_,_,loader,fun w => ?_⟩
  obtain ⟨t,h,f⟩ := loader_total w
  exact ⟨t,h,_,f,Iff.rfl⟩

def loadSweeps (z : Instance) (back : Bool) :=
  (VM.code z back).length+1+1+(VM.steps z back+1)

theorem load_time (z : Instance) (back : Bool) :
    2*loadSweeps z back = VM.Pipeline.loadTime back z + 3 := by
  unfold loadSweeps VM.Pipeline.loadTime
  omega

theorem loaded_generated (z : Instance) (back : Bool) :
    First loaded loaded.start (initialData loaded (VM.code z back).reverse)
      (loadSweeps z back) (VM.decision z back) := by
  have g := VM.physical (VM.Initial.left z) (VM.Initial.right z) back z.left.start z.point
  have h := Driver.localFirst VM.prog ⟨g.1,g.2.1⟩
  have f := physical_first VM.prog bit h
  change First _ _ _ (2*VM.steps z back/2+1) _ at f
  rw [show 2*VM.steps z back / 2 = VM.steps z back by omega] at f
  exact transfer _ _ (install_run (VM.code z back)) f

theorem load_correct (z : Instance) (back : Bool) (ok : legal z) :
    let v := (VM.code z back).reverse
    let t := DoubleSweep.cost v.length (loadSweeps z back)
    loader.FirstHalt v t (VM.decision z back) ∧ t ≤ 100*(v.length+2)^2 ∧
      (VM.decision z back = true ↔ Related z back ok) := by
  have h : loader.FirstHalt (VM.code z back).reverse
      (DoubleSweep.cost (VM.code z back).reverse.length (loadSweeps z back))
      (VM.decision z back) := halt _ _ _ loaded_aligned (loaded_generated z back)
  obtain ⟨t,le,g⟩ := loader_total (VM.code z back).reverse
  exact ⟨h,(loader.firstHalt_unique g h).1 ▸ le,VM.semantic z back ok⟩

end ATL.Encoding.Listed.Relation.StackSweep
