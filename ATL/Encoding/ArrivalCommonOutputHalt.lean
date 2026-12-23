import ATL.Encoding.ArrivalCommonOutput

/-! The last two transitions inspect the blank on the right and then,
after the rewind, the blank on the left. The empty word also takes both. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput
open Physical

def begin (w : Word) : Pair := ⟨.copy,place w,place []⟩

def finish (w : Word) : Pair := ⟨.done,place [],located w 0⟩

def cost (w : Word) := w.length + 1 + w.length + 1

theorem enter (x : Word) :
    step ⟨.copy,place [],next x⟩ =
      ⟨.rewind,place [],located x ((x.length : Int)-1)⟩ := by
  have e := stay (place [])
  have h := slide x x.length .left
  change move (place []) ⟨none,.stay⟩ = _ at e
  rw [step,Physical.top,List.head?_nil,rule]
  dsimp only
  rw [e]
  exact congrArg (Pair.mk .rewind (place [])) h

theorem last (x : Word) :
    step ⟨.rewind,place [],located x (-1)⟩ = finish x := by
  have h := slide x (-1) .right
  have e : (Physical.scan (located x (-1))).isSome = false := rfl
  simp only [step,rule,e,Bool.false_eq_true,if_false,stay,finish,h]
  rfl

theorem before (w : Word) :
    run (w.length+1+w.length) (begin w) = ⟨.rewind,place [],located w (-1)⟩ := by
  have g := copy w []
  rw [List.nil_append] at g
  rw [add,add w.length]
  have blank : next [] = place [] := by
    simp [next,located,place]
    funext j; simp [content,cells]
  rw [blank] at g
  change run w.length (step (run w.length ⟨.copy,place w,place []⟩)) = _
  rw [g,enter,rewind w _ (Nat.le_refl _)]

theorem fixed {x : Pair} (h : x.pc = .done) (n : Nat) : run n x = x := by
  have e : step x = x := by cases x; simp_all [step,rule,stay]
  induction n with
  | zero => rfl
  | succ n ih => rw [run,e,ih]

theorem first (w : Word) :
    run (cost w) (begin w) = finish w ∧
    ∀ n, (run n (begin w)).pc = .done ↔ cost w ≤ n := by
  have g : run (cost w) (begin w) = finish w := by
    rw [cost,add,before]
    exact last w
  refine ⟨g,fun n => ⟨?_,?_⟩⟩
  · intro hn
    apply Classical.byContradiction
    intro late
    unfold cost at late
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show n ≤ w.length+1+w.length by omega)
    have h := before w
    rw [e,add,fixed hn] at h
    rw [h] at hn
    contradiction
  · intro le
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le le
    rw [e,add,g,fixed (by rfl)]
    rfl

end ATL.Encoding.Listed.Forward.Common.LinearOutput
