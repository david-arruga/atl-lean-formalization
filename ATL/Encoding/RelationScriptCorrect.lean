import ATL.Encoding.RelationScript

namespace ATL.Encoding.Listed.Relation.VM.Script
open Forward Stack

variable {s : Cmd} {x y : Data} {t : Nat}

theorem simulate (r : Runs s x y t) (c pre post : List Ins) (j : Nat)
    (e : c = pre ++ compile s pre.length j ++ post) :
    Local.run (prog c) t (st c pre.length x) = st c j y := by
  induction r generalizing pre post j with
  | act f x =>
    rw [compile,List.append_assoc,List.singleton_append] at e
    exact single _ _ _ _ _ e
  | @seq a b x y z t u g h ih ig =>
    rw [compile] at e
    have q := ih pre (compile b (pre.length+size a) j ++ post) (pre.length+size a)
      (by simpa only [List.append_assoc] using e)
    have m := ig (pre ++ compile a pre.length (pre.length+size a)) post j
      (by simpa only [List.length_append,length,List.append_assoc] using e)
    rw [Local.add,q]
    rw [List.length_append,length] at m
    exact m
  | @stop f a x b =>
    rw [compile,List.append_assoc,List.cons_append] at e
    have g := single _ _ _ _ x e
    simp only [b,Bool.false_eq_true,if_false] at g
    exact g
  | @more f a x y z t u b h g ih ig =>
    have tail := ig pre post j e
    rw [compile,List.append_assoc,List.cons_append] at e
    let l : Ins := fun v => (if f v then pre.length+1 else j,idle)
    have q := single _ _ _ _ x e
    simp only [b,if_true] at q
    have m := ih (pre ++ [l]) post pre.length
      (by simpa only [l,List.length_append,List.length_cons,List.length_nil,
        List.append_assoc,List.cons_append,List.nil_append] using e)
    rw [List.length_append,List.length_cons,List.length_nil] at m
    rw [Local.add,Local.add _ 1 t]
    change Local.run _ u (Local.run _ t (Local.step _ _)) = _
    rw [q]
    exact (congrArg (Local.run _ u) m).trans tail

def code (s : Cmd) := compile s 0 (size s)
def program (s : Cmd) := prog (code s)
def entry (s : Cmd) (x : Data) := st (code s) 0 x
def exitAt (s : Cmd) (x : Data) := st (code s) ((code s).length+1) x

theorem first (h : Runs s x y t) :
    Local.run (program s) (t+1) (entry s x) = exitAt s y ∧
    ∀ n, (program s).final (Local.run (program s) n (entry s x)).pc = true ↔ t+1 ≤ n := by
  have g := simulate h (code s) [] [] (size s) (by simp [code])
  have e : size s = (code s).length := (length s _ _).symm
  rw [e] at g
  apply Local.halt _ g
  · simp [prog,st,pc]
  · have a : (code s)[(code s).length]? = none := by simp
    simp only [Local.step,prog,st,pc,rule,Nat.min_eq_left (Nat.le_succ _),
      beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self _)),Bool.false_eq_true,if_false,a]
    rfl
  · simp [prog,exitAt,st,pc]

theorem physical (h : Runs s x y t) :
    (Driver.localTape (program s)).First (Local.install (entry s x)) (2*(t+1))
      (Local.install (exitAt s y)) :=
  Driver.localFirst _ (Local.physical _ (first h))

end ATL.Encoding.Listed.Relation.VM.Script
