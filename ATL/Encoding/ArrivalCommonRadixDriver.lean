import ATL.Encoding.ArrivalCommonRadixArchive

/-! A directory driver. Accumulate commands in reverse on the player
stack, protecting them below a delimited record during PrefixRun.
Parameter copies are performed one mark at a time. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Driver
open Stack Op Pipeline.Finite

def save (l : Word) (d : Bank Word) : Bank Word :=
  { d with player := d.player ++ false :: l }

def mask (h : Bank (Option Bool)) : Bank (Option Bool) :=
  { h with player := if h.player.getD false then some true else none }

def Unary (d : Bank Word) : Prop := ∃ i, d.player = unary i

theorem view (l : Word) (d : Bank Word) (h : Unary d) :
    mask (top (save l d)) = top d := by
  obtain ⟨i,e⟩ := h
  cases i <;> simp only [mask,save,top,e,unary] <;> rfl

theorem preserve (l : Word) (d : Bank Word) (o : Bank Op) (h : Unary d)
    (ok : Protect.Safe (top d).player o.player) :
    applyOps (save l d) o = save l (applyOps d o) ∧ Unary (applyOps d o) := by
  obtain ⟨i,e⟩ := h
  have aux : update o.player (d.player ++ false :: l) =
      update o.player d.player ++ false :: l ∧
      ∃ j, update o.player d.player = unary j := by
    rcases ok with f | f | ⟨f,g⟩
    · rw [f,e]
      exact ⟨rfl,i,rfl⟩
    · rw [f,e]
      exact ⟨rfl,i+1,rfl⟩
    · rw [f,e]
      cases i with
      | zero => simp [top,e,unary] at g
      | succ i => exact ⟨rfl,i,rfl⟩
  refine ⟨?_,aux.2⟩
  simp only [applyOps,save,aux.1]

inductive PC where
  | start | rows | dest | addr | base | count | labels | backaddr | backbase | backcount | backlabels | getrows | getdest | getaddr | getbase | getcount | getlabels | send | reverse | done
  | call (q : PrefixRun.PC)
  | skip (q : Census.PC)
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.start,.rows,.dest,.addr,.base,.count,.labels,.backaddr,.backbase,.backcount,.backlabels,.getrows,.getdest,.getaddr,.getbase,.getcount,.getlabels,.send,.reverse,.done] ++
    Cover.all.map PC.call ++ Cover.all.map PC.skip,by
    intro q
    cases q with
    | call j => exact List.mem_append_left _ (List.mem_append_right _ (unary_mem PC.call j))
    | skip j => exact List.mem_append_right _ (unary_mem PC.skip j)
    | _ => simp⟩

def mark := { idle with player := push false }
def copy := { idle with player := push true, pending := push true }

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .start,h =>
    if h.bits.isSome then (.rows,{ mark with bits := pop })
    else (.reverse,idle)
  | .rows,h =>
    if h.bits.isSome then (.rows,{ idle with player := push true, bits := pop })
    else (.dest,mark)
  | .dest,h =>
    if h.left.isSome then (.dest,{ idle with player := push true, left := pop })
    else (.addr,mark)
  | .addr,h =>
    if h.width.isSome then (.addr,{ copy with width := pop })
    else (.backaddr,mark)
  | .backaddr,h =>
    if h.pending.isSome then (.backaddr,{ idle with pending := pop, width := push true })
    else (.base,idle)
  | .base,h =>
    if h.size.isSome then (.base,{ copy with size := pop })
    else (.backbase,mark)
  | .backbase,h =>
    if h.pending.isSome then (.backbase,{ idle with pending := pop, size := push true })
    else (.count,idle)
  | .count,h =>
    if h.right.isSome then (.count,{ copy with right := pop })
    else (.backcount,mark)
  | .backcount,h =>
    if h.pending.isSome then (.backcount,{ idle with pending := pop, right := push true })
    else (.labels,idle)
  | .labels,h =>
    if h.usedPlayer.isSome then (.labels,{ copy with usedPlayer := pop })
    else (.backlabels,mark)
  | .backlabels,h =>
    if h.pending.isSome then (.backlabels,{ idle with pending := pop, usedPlayer := push true })
    else (.call .read,idle)

  | .call .done,_ => (.getlabels,{ idle with player := pop })
  | .call q,h =>
    let z := PrefixRun.rule q (mask h)
    (.call z.1,z.2)
  | .getrows,h =>
    if h.player.getD false then (.getrows,{ idle with player := pop, bits := push true })
    else (.send,{ idle with player := pop })
  | .getdest,h =>
    if h.player.getD false then (.getdest,{ idle with player := pop, left := push true })
    else (.getrows,{ idle with player := pop })
  | .getaddr,h =>
    if h.player.getD false then (.getaddr,{ idle with player := pop, width := push true })
    else (.getdest,{ idle with player := pop })
  | .getbase,h =>
    if h.player.getD false then (.getbase,{ idle with player := pop, size := push true })
    else (.getaddr,{ idle with player := pop })
  | .getcount,h =>
    if h.player.getD false then (.getcount,{ idle with player := pop, right := push true })
    else (.getbase,{ idle with player := pop })
  | .getlabels,h =>
    if h.player.getD false then (.getlabels,{ idle with player := pop, usedPlayer := push true })
    else (.getcount,{ idle with player := pop })

  | .send,h =>
    match h.dst with
    | some a => (.send,{ idle with dst := pop, player := push a })
    | none => (.skip (.menu .player),{ idle with action := push true })
  | .skip .next,_ => (.start,idle)
  | .skip q,h =>
    let z := Advance.rule q h
    (.skip z.1,z.2)
  | .reverse,h =>
    match h.player with
    | some a => (.reverse,{ idle with player := pop, dst := push a })
    | none => (.done,idle)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def wrap (l : Word) (s : Local.State PrefixRun.PC) : Local.State PC :=
  ⟨.call s.pc,save l s.data⟩

theorem dispatch (q : PrefixRun.PC) (h : PrefixRun.prog.final q = false)
    (t : Bank (Option Bool)) :
    rule (.call q) t =
      let z := PrefixRun.rule q (mask t)
      (PC.call z.1,z.2) := by
  cases q <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

theorem link (l : Word) (s : Local.State PrefixRun.PC)
    (h : PrefixRun.prog.final s.pc = false) (u : Unary s.data) :
    Local.step prog (wrap l s) = wrap l (Local.step PrefixRun.prog s) ∧
    Unary (Local.step PrefixRun.prog s).data := by
  have g : prog.final (wrap l s).pc = false := rfl
  have ok := preserve l s.data (PrefixRun.rule s.pc (top s.data)).2 u
    (Archive.safe (top s.data) s.pc)
  simp only [Local.step,h,g,Bool.false_eq_true,if_false]
  refine ⟨?_,ok.2⟩
  change (let z := rule (.call s.pc) (top (save l s.data))
          Local.State.mk z.1 (applyOps (save l s.data) z.2)) = _
  rw [dispatch _ h,view _ _ u]
  simp only [ok.1]
  rfl

theorem simulate (l : Word) {x y : Local.State PrefixRun.PC} {t : Nat}
    (u : Unary x.data) (h : Local.run PrefixRun.prog t x = y ∧
      ∀ j, PrefixRun.prog.final (Local.run PrefixRun.prog j x).pc = true ↔ t ≤ j) :
    Local.run prog t (wrap l x) = wrap l y := by
  induction t generalizing x with
  | zero => exact congrArg (wrap l) h.1
  | succ t ih =>
    have live : PrefixRun.prog.final x.pc = false :=
      Bool.eq_false_iff.mpr (fun e => Nat.not_succ_le_zero _ ((h.2 0).mp e))
    obtain ⟨e,g⟩ := link l x live u
    rw [Local.run,e]
    refine ih g ⟨h.1,fun j => ?_⟩
    exact (h.2 (j+1)).trans Nat.succ_le_succ_iff


def skip (s : Local.State Census.PC) : Local.State PC := ⟨.skip s.pc,s.data⟩

theorem skipStep (s : Local.State Census.PC) (h : Advance.prog.final s.pc = false) :
    Local.step prog (skip s) = skip (Local.step Advance.prog s) := by
  obtain ⟨q,d⟩ := s
  cases q <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

end ATL.Encoding.Listed.Forward.Common.Restricted.Driver
