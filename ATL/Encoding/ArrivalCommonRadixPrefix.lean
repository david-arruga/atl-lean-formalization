import ATL.Encoding.ArrivalCommonRadixProtect
import ATL.Encoding.ArrivalCommonRadixLabels

/-! One finite row controller. The first read saves the labels once.
The sweep borrows a delimited counter. After unloading the returned
configuration we enter Labels immediately after its read phase. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun
open Stack Op Pipeline.Finite

inductive PC where
  | read | width | base | sep | count
  | sweep (q : MenusRun.PC)
  | players | getBase | getWidth
  | finish (q : Labels.PC)
  | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.read,.width,.base,.sep,.count,.players,.getBase,.getWidth,.done] ++
    Cover.all.map PC.sweep ++ Cover.all.map PC.finish,by
    intro q
    cases q with
    | sweep j => exact List.mem_append_left _ (List.mem_append_right _ (unary_mem PC.sweep j))
    | finish j => exact List.mem_append_right _ (unary_mem PC.finish j)
    | _ => simp⟩

def delim := { idle with pending := push false }

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .read,h =>
    if h.usedPlayer.isSome then (.read,{ idle with
      usedPlayer := pop, menu := pop, usedAction := push (h.menu.getD false) })
    else (.width,{ delim with usedAction := push false })
  | .width,h =>
    if h.width.isSome then (.width,{ idle with width := pop, pending := push true })
    else (.base,delim)
  | .base,h =>
    if h.size.isSome then (.base,{ idle with size := pop, pending := push true })
    else (.sep,{ delim with right := pop })
  | .sep,_ => (.count,delim)
  | .count,h =>
    if h.right.isSome then (.count,{ idle with right := pop, pending := push true })
    else (.sweep (.call (.measure false .seek)),idle)
  | .sweep .done,_ => (.players,{ idle with
      pending := pop, right := push true, usedAction := pop })
  | .sweep q,h =>
    let z := MenusRun.rule q (Protect.mask h)
    (.sweep z.1,z.2)
  | .players,h =>
    if h.pending.getD false then (.players,{ idle with pending := pop, right := push true })
    else (.getBase,{ idle with pending := pop })
  | .getBase,h =>
    if h.pending.getD false then (.getBase,{ idle with pending := pop, size := push true })
    else (.getWidth,{ idle with pending := pop })
  | .getWidth,h =>
    if h.pending.getD false then (.getWidth,{ idle with pending := pop, width := push true })
    else (.finish (.call .look),{ idle with pending := pop })
  | .finish .done,_ => (.done,idle)
  | .finish q,h =>
    let z := Labels.rule q h
    (.finish z.1,z.2)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def wrap (l : Word) (s : Local.State MenusRun.PC) : Local.State PC :=
  ⟨.sweep s.pc,Protect.save l s.data⟩

theorem dispatch (q : MenusRun.PC) (h : MenusRun.prog.final q = false)
    (t : Bank (Option Bool)) :
    rule (.sweep q) t =
      let z := MenusRun.rule q (Protect.mask t)
      (PC.sweep z.1,z.2) := by
  cases q <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

theorem link (l : Word) (s : Local.State MenusRun.PC)
    (h : MenusRun.prog.final s.pc = false) (u : Protect.Unary s.data) :
    Local.step prog (wrap l s) = wrap l (Local.step MenusRun.prog s) ∧
    Protect.Unary (Local.step MenusRun.prog s).data := by
  have g : prog.final (wrap l s).pc = false := rfl
  have ok := Protect.preserve l s.data (MenusRun.rule s.pc (top s.data)).2 u
    (Protect.safe s.pc (top s.data))
  simp only [Local.step,h,g,Bool.false_eq_true,if_false]
  refine ⟨?_,ok.2⟩
  change (let z := rule (.sweep s.pc) (top (Protect.save l s.data))
          Local.State.mk z.1 (applyOps (Protect.save l s.data) z.2)) = _
  rw [dispatch _ h,Protect.view _ _ u]
  simp only [ok.1]
  rfl

theorem simulate (l : Word) {x y : Local.State MenusRun.PC} {t : Nat}
    (u : Protect.Unary x.data) (h : Local.run MenusRun.prog t x = y ∧
      ∀ j, MenusRun.prog.final (Local.run MenusRun.prog j x).pc = true ↔ t ≤ j) :
    Local.run prog t (wrap l x) = wrap l y := by
  induction t generalizing x with
  | zero => exact congrArg (wrap l) h.1
  | succ t ih =>
    have live : MenusRun.prog.final x.pc = false :=
      Bool.eq_false_iff.mpr (fun e => Nat.not_succ_le_zero _ ((h.2 0).mp e))
    obtain ⟨e,g⟩ := link l x live u
    rw [Local.run,e]
    refine ih g ⟨h.1,fun j => ?_⟩
    exact (h.2 (j+1)).trans Nat.succ_le_succ_iff

def last (s : Local.State Labels.PC) : Local.State PC := ⟨.finish s.pc,s.data⟩

theorem finishStep (s : Local.State Labels.PC) (h : Labels.prog.final s.pc = false) :
    Local.step prog (last s) = last (Local.step Labels.prog s) := by
  obtain ⟨q,d⟩ := s
  cases q <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

end ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun
