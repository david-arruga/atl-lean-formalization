import ATL.Encoding.ArrivalCommonRadixArity

/-! Compile one inline menu. A second measurement after the action
loop recovers the arity for its literal prefix without an extra tape. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Inline
open Stack Op Pipeline.Finite

inductive PC where
  | measure (again : Bool) (q : Arity.PC)
  | probe | loop (q : Repeat.PC) | zero | item | tag | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.probe,.zero,.item,.tag,.done] ++ applyAll (Cover.all.map PC.measure) ++
    Cover.all.map PC.loop,by
    intro q
    cases q with
    | loop j => exact List.mem_append_right _ (unary_mem PC.loop j)
    | measure b j =>
      exact List.mem_append_left _ (List.mem_append_right _ (apply_mem (unary_mem PC.measure b) j))
    | _ => simp⟩

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .measure false .done,_ => (.probe,{ idle with bits := pop })
  | .measure true .done,_ => (.zero,{ idle with dst := push false })
  | .measure b q,h =>
    let z := Arity.rule q h
    (.measure b z.1,z.2)
  | .probe,h =>
    if h.bits.isSome then (.loop .test,{ idle with bits := push true })
    else (.zero,{ idle with dst := push false })
  | .loop .done,_ => (.measure true .seek,idle)
  | .loop q,h =>
    let z := Repeat.rule q h
    (.loop z.1,z.2)
  | .zero,_ => (.item,{ idle with dst := push false })
  | .item,h =>
    if h.bits.isSome then (.tag,{ idle with bits := pop, dst := push true })
    else (.done,idle)
  | .tag,_ => (.item,{ idle with dst := push false })
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def scan (b : Bool) (s : Local.State Arity.PC) : Local.State PC := ⟨.measure b s.pc,s.data⟩
def loop (s : Local.State Repeat.PC) : Local.State PC := ⟨.loop s.pc,s.data⟩

theorem measureStep (b : Bool) (s : Local.State Arity.PC) (h : Arity.prog.final s.pc = false) :
    Local.step prog (scan b s) = scan b (Local.step Arity.prog s) := by
  obtain ⟨q,d⟩ := s
  cases b <;> cases q <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

theorem loopStep (s : Local.State Repeat.PC) (h : Repeat.prog.final s.pc = false) :
    Local.step prog (loop s) = loop (Local.step Repeat.prog s) := by
  obtain ⟨q,d⟩ := s
  cases q <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

def st (q : PC) (m f v : Word) (t : Nat) : Local.State PC :=
  ⟨q,(Repeat.waiting m f v t).data⟩

def prepend : Nat → Word → Word
  | 0,v => v
  | t+1,v => false :: true :: prepend t v

theorem commute (t : Nat) (v : Word) :
    prepend t (false::true::v) = false::true::prepend t v := by
  induction t <;> simp [prepend, *]

theorem emit (m f v : Word) (t : Nat) :
    Local.run prog (2*t) (st .item m f v t) =
      st .item m f (prepend t v) 0 := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,Local.run,Local.run]
    change Local.run prog _ (st .item m f (false::true::v) t) = _
    rw [ih,commute,prepend]

theorem header (t : Nat) (v : Word) :
    prepend t (false::false::v) = Source.copy (putHeader t []) ++ v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [prepend,ih]
    rfl

variable {k : Nat} (d : Menus k) (p : Fin k) (b n : Nat)
def boot (m f v : Word) := scan false (Arity.boot m f v)
def result (m f v : Word) := st .done m f v 0

def middle :=
  let t := (d p).val
  if t = 1 then 1
  else (Repeat.time d p b n t + 1) + (1 + (Arity.time d p + (2 + 2*t)))

def steps := Arity.time d p + (2 + middle d p b n) + 1

theorem prepared (u v : Word) :
    let m := Source.headers (Setup.radices d) ++ u
    let f := Repeat.setup p b n
    Local.run prog (Arity.time d p + (2 + middle d p b n)) (boot m f v) =
      st .item m f (Source.menu d b n p ++ v) 0 := by
  intro m f
  have g := Arity.complete v d p b n u
  rw [boot,Local.add,Local.segment Arity.prog prog (scan false) (measureStep false) g,
    Local.add prog 2]
  by_cases h : (d p).val = 1
  · rw [Source.menu,if_pos h,middle]
    simp only [h,if_true]
    rfl
  · have gt : 2 ≤ (d p).val := by have := (d p).property; omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le gt
    have e : (d p).val = r+2 := by omega
    have enter :
        Local.run prog 2 (scan false (Arity.result m f v (d p).val)) =
          loop (Repeat.waiting m f v (d p).val) := by rw [e]; rfl
    have calls := Repeat.complete d p b n (d p).val u v
    let w := Repeat.instructions d p b n (d p).val ++ v
    have fin := Arity.complete w d p b n u
    rw [enter,middle]
    simp only [if_neg h]
    rw [Local.add,Local.segment Repeat.prog prog loop loopStep calls,Local.add prog 1]
    change Local.run prog _ (scan true (Arity.boot m f w)) = _
    rw [Local.add,Local.segment Arity.prog prog (scan true) (measureStep true) fin,Local.add prog 2]
    change Local.run prog _ (st .item m f (false::false::w) (d p).val) = _
    rw [emit,header,Repeat.inline_eq d p b n h,List.append_assoc]

theorem complete (u v : Word) :
    let m := Source.headers (Setup.radices d) ++ u
    let f := Repeat.setup p b n
    let z := boot m f v
    Local.run prog (steps d p b n) z = result m f (Source.menu d b n p ++ v) ∧
    ∀ j, prog.final (Local.run prog j z).pc = true ↔ steps d p b n ≤ j := by
  intro m f z
  apply Local.halt prog (y := st .item m f (Source.menu d b n p ++ v) 0)
  · exact prepared d p b n u v
  · rfl
  · rfl
  · rfl

theorem physical (x : GameInput) (s : State x) (a : Player x) (u v : Word) :
    let m := Select.input x s u
    let f := Repeat.setup a (Direct.base x s) x.game.copies.length
    let t := 2*steps (x.rows s).menus a (Direct.base x s) x.game.copies.length
    let z := Local.install (boot m f v)
    Local.after prog t z =
      Local.install (result m f ((RadixRow.menu x s a).flatMap RadixRow.code ++ v)) ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ t ≤ j := by
  have h := Local.physical prog (complete (x.rows s).menus a (Direct.base x s)
    x.game.copies.length (Source.rest (x.rows s) u) v)
  simp only [Select.input_eq,← Source.menu_eq]
  exact h

end ATL.Encoding.Listed.Forward.Common.Restricted.Inline
