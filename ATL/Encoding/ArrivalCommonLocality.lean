import ATL.Encoding.ArrivalCommonActions

/-! No reachable-state hypothesis is needed to factor the transition.
The input reader has a single control state and writes back its symbol. -/
namespace ATL.Encoding.Listed.Forward.Common.Pipeline
open Physical Complexity

theorem reader_idle (c : Config 1 0) : Gate.reader.tick c = c := by
  cases c
  simp [Machine.tick,Gate.reader,Motion.offset]
  funext i
  split <;> simp_all

theorem local_second (a : Gate.System 1 0) (e : Side) (q : Local.Phase Writer.PC) :
    let x : System := ⟨a,e,some q⟩
    tick x = act x (instruction (inspect x)) := by
  cases q with
  | fetch p =>
    cases h : Writer.prog.final p <;>
      simp only [tick,view,Local.pulse,h,Bool.false_eq_true,if_false,if_true,
        instruction,inspect,secondAction,act] <;> rfl
  | commit p z => rfl

theorem local_engine (c : Config 1 0) (m : Engine.System) (e : Side) :
    let x : System := ⟨⟨.engine,c,m⟩,e,none⟩
    tick x = act x (instruction (inspect x)) := by
  obtain ⟨q,w,d⟩ := m
  cases q with
  | fetch p =>
    cases h : p == .done <;>
      simp only [tick,Gate.answer,Engine.halted,h,Bool.false_eq_true,if_false,if_true,
        instruction,inspect,mainAction,act,Gate.tick,Engine.pulse,beq_self_eq_true,
        beq_iff_eq,reduceCtorEq] <;> rfl
  | commit p z => rfl

theorem locality (x : System) : tick x = act x (instruction (inspect x)) := by
  obtain ⟨⟨a,c,m⟩,e,q⟩ := x
  cases q with
  | some p => exact local_second _ _ _
  | none =>
    cases a with
    | engine => exact local_engine _ _ _
    | check =>
      change (⟨⟨.check,Gate.reader.tick c,m⟩,e,none⟩ : System) = ⟨⟨.check,c,m⟩,e,none⟩
      rw [reader_idle]
    | reject => rfl
    | seek | copy =>
      cases h : c.tape c.head <;>
        simp only [tick,Gate.answer,Gate.tick,h,instruction,inspect,act,Motion.offset,
          beq_iff_eq,reduceCtorEq,if_false,Int.add_zero,Int.sub_eq_add_neg] <;> rfl
    | write b =>
      simp only [tick,Gate.answer,Gate.tick,instruction,inspect,act,Motion.offset,
        beq_iff_eq,reduceCtorEq,if_false,Int.add_zero]

end ATL.Encoding.Listed.Forward.Common.Pipeline
