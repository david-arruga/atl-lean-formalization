import ATL.Encoding.ArrivalCommonRadixShared

/-! Enter the shared-field pass at the start of the row. Save the
labels on a protected tape and prepend their literals after the call. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Labels
open Stack Op Pipeline.Finite

inductive PC where
  | read | call (q : Seek.PC) | write | tag | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.read,.write,.tag,.done] ++ Cover.all.map PC.call,by
    intro q
    cases q with
    | call j => exact List.mem_append_right _ (unary_mem PC.call j)
    | _ => simp⟩

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .read,h =>
    if h.usedPlayer.isSome then (.read,{ idle with
      usedPlayer := pop, menu := pop, usedAction := push (h.menu.getD false) })
    else (.call .look,idle)
  | .call .done,_ => (.write,idle)
  | .call q,h =>
    let z := Seek.rule q h
    (.call z.1,{z.2 with usedAction := keep})
  | .write,h =>
    match h.usedAction with
    | none => (.done,idle)
    | some b => (.tag,{ idle with usedAction := pop, dst := push b })
  | .tag,_ => (.write,{ idle with dst := push false })
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def embed (l : Word) (s : Local.State Seek.PC) : Local.State PC :=
  ⟨.call s.pc,{s.data with usedAction := l}⟩

set_option maxHeartbeats 1500000 in
theorem link (l : Word) (s : Local.State Seek.PC) (h : Seek.prog.final s.pc = false) :
    Local.step prog (embed l s) = embed l (Local.step Seek.prog s) := by
  obtain ⟨q,d⟩ := s
  cases q with
  | call r =>
    cases r with
    | send j => cases j <;> rfl
    | tag j => cases j <;> rfl
    | _ => rfl
  | done => exact False.elim (Bool.noConfusion (show true = false from h))
  | _ => rfl

def boot (m : Word) (p k b n : Nat) (l v : Word) : Local.State PC :=
  ⟨.read,{ (Seek.boot m k b n v).data with usedAction := l, usedPlayer := unary p }⟩

def out (q : PC) (m l v : Word) : Local.State PC :=
  ⟨q,{ (Seek.result m v).data with usedAction := l }⟩

theorem read (w m : Word) (k b n : Nat) (l v : Word) :
    Local.run prog (w.length+1) (boot (w ++ m) w.length k b n l v) =
      embed (w.reverse ++ l) (Seek.boot m k b n v) := by
  induction w generalizing l with
  | nil => rfl
  | cons d w ih =>
    simp only [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc]
    exact ih (d::l)

theorem write (l m v : Word) :
    Local.run prog (2*l.length) (out .write m l v) =
      out .write m [] (Source.copy l.reverse ++ v) := by
  induction l generalizing v with
  | nil => rfl
  | cons d l ih =>
    rw [List.length_cons,Nat.mul_succ,Local.run,Local.run]
    change Local.run prog _ (out .write m l (false::d::v)) = _
    rw [ih]
    simp [Source.copy,RadixRow.literal,RadixRow.code,List.append_assoc]

variable {k : Nat} (d : Menus k) (p b n : Nat)
def steps := (p+1) + (Seek.steps d b n + (1 + 2*p)) + 1

theorem complete (w u v : Word) :
    let m := Source.headers (Setup.radices d) ++ u
    let z := boot (w ++ m) w.length k b n [] v
    let y := out .done m [] (Source.copy w ++ (Source.shared d b n ++ v))
    Local.run prog (steps d w.length b n) z = y ∧
    ∀ t, prog.final (Local.run prog t z).pc = true ↔ steps d w.length b n ≤ t := by
  intro m z y
  apply Local.halt prog (y := out .write m [] (Source.copy w ++ (Source.shared d b n ++ v)))
  · unfold z m
    rw [Local.add,read,List.append_nil,Local.add,
      Local.segment Seek.prog prog (embed w.reverse) (link w.reverse) (Seek.complete d b n u v),
      Local.add prog 1]
    have h := write w.reverse m (Source.shared d b n ++ v)
    rw [List.length_reverse,List.reverse_reverse] at h
    exact h
  · rfl
  · rfl
  · rfl

theorem physical (x : GameInput) (s : State x) (tail continuation : Word) :
    let t := 2*steps (x.rows s).menus x.atoms.val (Direct.base x s) x.game.copies.length
    let z := Local.install (boot ((x.rows s).bits ++ tail) x.atoms.val x.players.val
      (Direct.base x s) x.game.copies.length [] continuation)
    let w := RadixRow.literal (x.rows s).labels.toList ++ RadixRow.shared x s
    Local.after prog t z =
      Local.install (out .done (Select.input x s tail) [] (w.flatMap RadixRow.code ++ continuation)) ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ t ≤ j := by
  have h := Local.physical prog (complete (x.rows s).menus (Direct.base x s)
    x.game.copies.length (x.rows s).labels.toList (Source.rest (x.rows s) tail) continuation)
  simp only [Vector.length_toList,Source.shared_eq] at h
  simp only [Select.input_eq,GameRow.bits,Source.heads,List.append_assoc,Source.rest,
    List.flatMap_append]
  exact h

end ATL.Encoding.Listed.Forward.Common.Restricted.Labels
