import ATL.Encoding.RelationStackPoint

/-! A script may borrow fifteen active lanes while any finite family
of other stacks remains unchanged. Only the charged exit can reroute
the entire bank, including the saved lanes. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward

variable {I J Q R S : Type}

def joinData (s : Data I) (f : Data J) : Data (I ⊕ J) := Sum.elim s f

def protect (a : Plan I) : Plan (I ⊕ J)
  | .inl i => ((a i).1.map Sum.inl,(a i).2)
  | .inr j => (some (.inr j),.keep)

theorem protect_eq (a : Plan I) (s : Data I) (f : Data J) :
    apply (protect a) (joinData s f) = joinData (apply a s) f := by
  funext k
  cases k with
  | inl i =>
    cases h : (a i).1 <;> simp [apply,protect,source,joinData,h]
  | inr j => rfl

def framedStage (c : Script.Cmd) (q : R) (a : Plan (Port ⊕ J)) :
    Stage (ScriptPC c) R (Port ⊕ J) where
  start := entryPC c
  input _ := blank
  answer _ := none
  rule p v :=
    if (Script.program c).final p then (.inr q,a) else
      let z := (Script.program c).rule p (unpack (fun i => v (.inl i)))
      (.inl z.1,protect (actions z.2))

theorem framed_run (c : Script.Cmd) (q : R) (a : Plan (Port ⊕ J)) (f : Data J)
    (x : Local.State (ScriptPC c)) (d : Nat)
    (last : (Script.program c).final (Local.run (Script.program c) d x).pc = true)
    (live : ∀ j, j < d → (Script.program c).final
      (Local.run (Script.program c) j x).pc = false) :
    Transfer (framedStage c q a) x.pc (joinData (pack x.data) f) (d+1)
      q (apply a (joinData (pack (Local.run (Script.program c) d x).data) f)) := by
  induction d generalizing x with
  | zero =>
    change (Script.program c).final x.pc = true at last
    apply Transfer.exit rfl
    simp [framedStage,last]
  | succ d ih =>
    have active : (Script.program c).final x.pc = false := live 0 (by omega)
    have rest := ih (Local.step (Script.program c) x) last (fun j h => live (j+1) (by omega))
    let z := (Script.program c).rule x.pc (Stack.top x.data)
    refine Transfer.more (q := z.1) (a := protect (actions z.2)) rfl ?_ ?_
    · have h : (fun i => column (joinData (pack x.data) f) 0 (.inl i)) =
          column (pack x.data) 0 := rfl
      simp only [framedStage,active,Bool.false_eq_true,if_false,h,tops,z]
    · rw [protect_eq,actions_eq]
      simpa only [z,Local.run,Local.step,active,Bool.false_eq_true,if_false] using rest

theorem framed_script {c : Script.Cmd} {x y t} (h : Script.Runs c x y t)
    (q : R) (a : Plan (Port ⊕ J)) (f : Data J) :
    Transfer (framedStage c q a) (entryPC c) (joinData (pack x) f)
      (t+2) q (apply a (joinData (pack y) f)) := by
  obtain ⟨eq,first⟩ := Script.first h
  have g := framed_run c q a f (Script.entry c x) (t+1) ((first _).mpr (Nat.le_refl _))
      (fun j lt => Bool.eq_false_iff.mpr (fun f => Nat.not_le_of_gt lt ((first j).mp f)))
  rw [eq] at g
  exact g

def splice (A : Stage Q R I) (B : Stage R S I) : Stage (Q ⊕ R) S I where
  start := .inl A.start
  input := A.input
  answer
    | .inl q => A.answer q
    | .inr r => B.answer r
  rule
    | .inl q,v =>
      let z := A.rule q v
      (.inl z.1,z.2)
    | .inr r,v =>
      let z := B.rule r v
      (z.1.map Sum.inr id,z.2)

variable (A : Stage Q R I) (B : Stage R S I)

theorem splice_right {r s d p t} (h : Transfer B r s d p t) :
    Transfer (splice A B) (.inr r) s d p t := by
  induction h with
  | @exit _ _ _ a live step =>
    refine Transfer.exit live ?_
    simp [splice,step]
  | @more _ _ _ q a _ _ live step _ ih =>
    refine Transfer.more (q := .inr q) (a := a) live ?_ ih
    simp [splice,step]

theorem splice_run {p s d r t e q u} (h : Transfer A p s d r t)
    (g : Transfer B r t e q u) :
    Transfer (splice A B) (.inl p) s (d+e) q u := by
  induction h with
  | @exit _ _ r a live step =>
    rw [Nat.one_add]
    refine Transfer.more (q := .inr r) (a := a) live ?_ (splice_right A B g)
    simp [splice,step]
  | @more _ _ _ r a _ _ live step _ ih =>
    rw [Nat.succ_add]
    refine Transfer.more (q := .inl r) (a := a) live ?_ (ih g)
    simp [splice,step]

end ATL.Encoding.Listed.Relation.StackSweep
