import ATL.Encoding.ArrivalCommonRadixPacking

/-! Exact first halt for the full program of a row. The menu headers,
table, suffix and output continuation are part of the tape equality.
The input includes the base and address width as separate unary counters. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun

variable {k : Nat} (d : Menus k) (b n : Nat) (u v : Word)

theorem swept (hk : 0 < k) :
    let m := Source.headers (Setup.radices d) ++ u
    let x := MenusRun.boot m (⟨k-1,by omega⟩ : Fin k) b n v
    let y := MenusRun.st .done m (Repeat.setup (⟨0,hk⟩ : Fin k) b n)
      ((List.finRange k).flatMap (Source.menu d b n) ++ v) 0
    Local.run MenusRun.prog (MenusRun.cost d b n k+1) x = y ∧
    ∀ j, MenusRun.prog.final (Local.run MenusRun.prog j x).pc = true ↔
      MenusRun.cost d b n k+1 ≤ j := by
  intro m x y
  apply Local.halt MenusRun.prog (y := MenusRun.st .next m (Repeat.setup (⟨0,hk⟩ : Fin k) b n)
    ((List.finRange k).flatMap (Source.menu d b n) ++ v) 0)
  · have g := MenusRun.sweep v d b n u (k-1) (by omega)
    rw [Nat.sub_add_cancel hk,MenusRun.body,List.take_of_length_le (by simp)] at g
    exact g
  · rfl
  · rfl
  · rfl

def tailTime (p : Nat) := Seek.steps d b n + (1 + 2*p) + 1

theorem suffix (l : Word) :
    let m := Source.headers (Setup.radices d) ++ u
    let x := Labels.embed l (Seek.boot m k b n v)
    let y := Labels.out .done m [] (Source.copy l.reverse ++ (Source.shared d b n ++ v))
    Local.run Labels.prog (tailTime d b n l.length) x = y ∧
    ∀ j, Labels.prog.final (Local.run Labels.prog j x).pc = true ↔
      tailTime d b n l.length ≤ j := by
  intro m x y
  apply Local.halt Labels.prog (y := Labels.out .write m []
    (Source.copy l.reverse ++ (Source.shared d b n ++ v)))
  · unfold x m
    rw [Local.add,Local.segment Seek.prog Labels.prog _ (Labels.link l)
      (Seek.complete d b n u v),Local.add Labels.prog 1]
    exact Labels.write l m (Source.shared d b n ++ v)
  · rfl
  · rfl
  · rfl

def steps (p : Nat) := loadTime p k b (indexWidth n) +
  ((MenusRun.cost d b n k+1) + (unloadTime k b (indexWidth n) + tailTime d b n p)) + 1

def result (m v : Word) : Local.State PC := ⟨.done,(Seek.result m v).data⟩

theorem complete (hk : 0 < k) (r : Word) :
    let m := Source.headers (Setup.radices d) ++ u
    let x := boot (r ++ m) r.length k b n v
    let y := result m (Source.program r d b n ++ v)
    Local.run prog (steps d b n r.length) x = y ∧
    ∀ j, prog.final (Local.run prog j x).pc = true ↔ steps d b n r.length ≤ j := by
  intro m x y
  apply Local.halt prog (y := last (Labels.out .done m [] (Source.program r d b n ++ v)))
  · unfold x m
    have e := simulate r.reverse ⟨0,rfl⟩ (swept d b n u v hk)
    have g := suffix d b n u ((List.finRange k).flatMap (Source.menu d b n) ++ v) r.reverse
    simp only [List.length_reverse,List.reverse_reverse] at g
    rw [Local.add,pack _ _ _ _ _ _ hk,Local.add,e,Local.add,unpack,
      Local.segment Labels.prog prog last finishStep g,Source.program,
      List.append_assoc,List.append_assoc]
  · rfl
  · rfl
  · rfl

theorem ledger (p : Nat) :
    steps d b n p = Labels.steps d p b n + (MenusRun.cost d b n k + 1) +
      (2*(k + b + indexWidth n) + 7) := by
  unfold steps loadTime unloadTime tailTime Labels.steps
  omega

theorem physical (x : GameInput) (s : State x) (tail continuation : Word) :
    let t := 2*steps (x.rows s).menus (Direct.base x s) x.game.copies.length x.atoms.val
    let z := Local.install (boot ((x.rows s).bits ++ tail) x.atoms.val x.players.val
      (Direct.base x s) x.game.copies.length continuation)
    let y := result (Select.input x s tail)
      ((RadixRow.commands x s).flatMap RadixRow.code ++ continuation)
    Local.after prog t z = Local.install y ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ t ≤ j := by
  have g := Local.physical prog (complete (x.rows s).menus (Direct.base x s)
    x.game.copies.length (Source.rest (x.rows s) tail) continuation
    x.players.property (x.rows s).labels.toList)
  simp only [Vector.length_toList,Source.stream] at g
  simp only [Select.input_eq,GameRow.bits,Source.heads,List.append_assoc,Source.rest]
  exact g

end ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun
