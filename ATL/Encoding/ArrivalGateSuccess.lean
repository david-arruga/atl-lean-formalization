import ATL.Encoding.ArrivalGateHalt

/-! Exact accepted branch. The first halt includes validation, orienting
the input and the complete forward computation. -/
namespace ATL.Encoding.Listed.Forward.Gate
open Complexity
variable {n a : Nat} (M : Machine n a)

def delay (w : Word) (t : Nat) := (t+1)+(3*w.length+2)

theorem started {w : Word} {t : Nat} (h : M.FirstHalt w t true)
    (back : (M.run w t).head = 0 ∧ (M.run w t).tape = Machine.initialTape w) (j : Nat) :
    run M (delay w t+j) (start M w) =
      active (M.run w t).control w (Engine.after j (loaded w)) := by
  rw [add,delay,add,accept M h back]
  change run M j (run M _ (seek _ _ 0)) = _
  rw [handoff,engine]

theorem accepted (x : GameInput) {t : Nat}
    (h : M.FirstHalt (encodeGame x) t true)
    (back : (M.run (encodeGame x) t).head = 0 ∧
      (M.run (encodeGame x) t).tape = Machine.initialTape (encodeGame x)) :
    let w := encodeGame x
    let j := delay w t+2*Engine.time x
    First M w j true ∧
    (run M j (start M w)).back.work.input = Physical.place (Shared.encode (Shared.pack x)) := by
  intro w j
  obtain ⟨g,f,_⟩ := Measure.physical x
  have pos : 0 < 2*Engine.time x := by unfold Engine.time; omega
  have live : Engine.halted (Engine.after (2*Engine.time x-1) (loaded (encodeGame x))).phase = false :=
    Bool.eq_false_iff.mpr (fun e => by have := (f _).mp e; omega)
  have last : Engine.halted (Engine.after (2*Engine.time x) (loaded (encodeGame x))).phase = true :=
    (f _).mpr (Nat.le_refl _)
  constructor
  · have eq : j = (delay w t+(2*Engine.time x-1))+1 := by unfold j; omega
    rw [eq]
    apply first
    · rw [started M h back]
      simp only [active,answer,live,Bool.false_eq_true,if_false]
    · rw [← eq,show j = delay (encodeGame x) t + _ from rfl,started M h back]
      simp only [active,answer,last,if_true]
  · unfold j
    rw [started M h back]
    exact g

end ATL.Encoding.Listed.Forward.Gate
