import ATL.Encoding.ArrivalCommonRadixGuard

/-! Connect the two machines by a fixed tape permutation, explicitly
draining all remaining counters and protecting the arbitrary suffix. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Join
open Stack Op Pipeline.Finite

inductive PC where
  | first (q : Extract.PC)
  | labels | players | volume | address | source
  | second (q : RadixRow.PC)
  | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.labels,.players,.volume,.address,.source,.done] ++
    Cover.all.map PC.first ++ Cover.all.map PC.second,by
    intro q
    cases q with
    | first j => exact List.mem_append_left _ (List.mem_append_right _ (unary_mem PC.first j))
    | second j => exact List.mem_append_right _ (unary_mem PC.second j)
    | _ => simp⟩

def route (d : Bank α) :=
  { d with left := d.dst, dst := d.left, width := d.right, right := d.width }

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .first q,h =>
    if Extract.prog.final q then (.labels,idle) else
      let z := Extract.rule q h
      (.first z.1,z.2)
  | .labels,h =>
    if h.usedPlayer.isSome then (.labels,{ idle with usedPlayer := pop })
    else (.players,idle)
  | .players,h =>
    if h.player.isSome then (.players,{ idle with player := pop })
    else (.volume,idle)
  | .volume,h =>
    if h.size.isSome then (.volume,{ idle with size := pop })
    else (.address,idle)
  | .address,h =>
    if h.hits.isSome then (.address,{ idle with hits := pop })
    else (.source,idle)
  | .source,h =>
    if h.width.isSome then (.source,{ idle with width := pop })
    else (.second .fetch,{ idle with right := push false })
  | .second q,h =>
    if RadixRow.machine.final q then (.done,{ idle with right := pop }) else
      let z := RadixRow.rule q (hidden (route h))
      (.second z.1,route z.2)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩
def first (s : Local.State Extract.PC) : Local.State PC := ⟨.first s.pc,s.data⟩
def second (u : Word) (s : Local.State RadixRow.PC) : Local.State PC :=
  ⟨.second s.pc,route (saved u s.data)⟩

theorem firstStep (s : Local.State Extract.PC) (h : Extract.prog.final s.pc = false) :
    Local.step prog (first s) = first (Local.step Extract.prog s) := by
  simp only [Local.step,first,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

theorem secondStep (u : Word) (s : Local.State RadixRow.PC)
    (h : RadixRow.machine.final s.pc = false) (a : Unary s.data) :
    Local.step prog (second u s) = second u (Local.step RadixRow.machine s) ∧
    Unary (Local.step RadixRow.machine s).data := by
  have g : prog.final (second u s).pc = false := rfl
  have ok := preserve u s.data (RadixRow.rule s.pc (top s.data)).2 a (safe _ _)
  simp only [Local.step,h,g,Bool.false_eq_true,if_false]
  refine ⟨?_,ok.2⟩
  have e : hidden (route (top (second u s).data)) = top s.data := view u s.data a
  change (let z := rule (.second s.pc) (top (second u s).data)
          Local.State.mk z.1 (applyOps (second u s).data z.2)) = _
  simp only [rule,h,Bool.false_eq_true,if_false,e]
  exact congrArg (fun d => Local.State.mk (PC.second (RadixRow.rule s.pc (top s.data)).1)
    (route d)) ok.1

theorem simulate (l : Word) {x y : Local.State RadixRow.PC} {t : Nat}
    (u : Unary x.data) (h : Local.run RadixRow.machine t x = y ∧
      ∀ j, RadixRow.machine.final (Local.run RadixRow.machine j x).pc = true ↔ t ≤ j) :
    Local.run prog t (second l x) = second l y := by
  induction t generalizing x with
  | zero => exact congrArg (second l) h.1
  | succ t ih =>
    have live : RadixRow.machine.final x.pc = false :=
      Bool.eq_false_iff.mpr (fun e => Nat.not_succ_le_zero _ ((h.2 0).mp e))
    obtain ⟨e,g⟩ := secondStep l x live u
    rw [Local.run,e]
    refine ih g ⟨h.1,fun j => ?_⟩
    exact (h.2 (j+1)).trans Nat.succ_le_succ_iff

end ATL.Encoding.Listed.Forward.Common.Restricted.Join
