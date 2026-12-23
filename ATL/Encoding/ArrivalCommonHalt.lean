import ATL.Encoding.ArrivalCommonReferences

/-! No caller-supplied counts. The only nonblank initial stack is the
input word with its optional suffix. The result is the forward codec,
including every header, index and slot. -/
namespace ATL.Encoding.Listed.Forward.Common.Writer

theorem input (d : Bare.Table) :
    Bare.encode d = preamble d ++ (RowPass.tableRows d).flatMap Scanner.ordinary := by
  change preamble d ++ (Shared.dictionary d.players d.atoms d.states d.keys).bits d.dict = _
  rw [RowPass.table_input]
  rfl

theorem output (d : Bare.Table) :
    encode (compress d) = preamble d ++ (RowPass.tableRows d).flatMap Scanner.compact := by
  have eq : @Scanner.compact d.players.val d.atoms.val d.states.val =
      fun r => (RowPass.outputField _ _ _ d.atoms.property).bits (pack r) :=
    funext fun r => Scanner.compact_eq r d.atoms.property
  rw [eq,RowPass.tableRows,List.flatMap_map]
  rfl

def cost (d : Bare.Table) :=
  setup d.players.val d.atoms.val d.states.val d.keys.val + many (RowPass.tableRows d) +
    (encode (compress d)).length

def target (d : Bare.Table) (s : Word) (q : PC := .done) :=
  atRow q d.players.val d.atoms.val d.states.val 0 s (encode (compress d)) []

theorem before (d : Bare.Table) (s : Word) :
    Local.run prog (cost d) (boot (Bare.encode d ++ s)) = target d s .reverse := by
  have n : (RowPass.tableRows d).length = d.keys.val := by simp [RowPass.tableRows]
  have g := ordered (RowPass.tableRows d) s (preamble d).reverse
  rw [n,← List.reverse_append,← output] at g
  have f := turn d.players.val d.atoms.val d.states.val (encode (compress d)).reverse s []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at f
  rw [cost,Local.add,Local.add prog (setup ..),input,List.append_assoc,prepare,g]
  exact f

def ticks (d : Bare.Table) := 2 * (cost d + 1)

theorem execution (d : Bare.Table) (s : Word) :
    let x := boot (Bare.encode d ++ s)
    Local.run prog (cost d + 1) x = target d s ∧
      ∀ n, prog.final (Local.run prog n x).pc = true ↔ cost d + 1 ≤ n :=
  Local.halt prog (before d s) rfl rfl rfl

theorem physical (d : Bare.Table) (s : Word) :
    let x := Local.install (boot (Bare.encode d ++ s))
    Local.after prog (ticks d) x = Local.install (target d s) ∧
      ∀ n, Local.stopped prog (Local.after prog n x).phase = true ↔ ticks d ≤ n :=
  Local.physical prog (execution d s)

theorem transfer (d : Bare.Table) (s : Word) :
    let x := Local.install (boot (Bare.encode d ++ s))
    let y := Local.after prog (ticks d) x
    y.tapes.hits = Physical.place (encode (compress d)) ∧
    y.tapes.right = Physical.place s ∧
    (∀ n, Local.stopped prog (Local.after prog n x).phase = true ↔ ticks d ≤ n) ∧
    read (encode (compress d)) = some (compress d,[]) := by
  dsimp only
  rw [(physical d s).1]
  exact ⟨rfl,rfl,(physical d s).2,(read_iff ..).mpr (List.append_nil _).symm⟩

end ATL.Encoding.Listed.Forward.Common.Writer
