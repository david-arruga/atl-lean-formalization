import ATL.Encoding.ArrivalCommonRadixClean

/-! No query, row offset, width or cardinality accompanies the bare game.
The suffix is arbitrary and stays on the input tape. No validity test is
asserted for an input outside this domain. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Extract
open Stack Slices MenuControl Block

variable (x : GameInput) (u : Word)

def rows := Source.later x (Driver.states x) u
def raw := putHeader x.players.val (putHeader x.atoms.val
  (putHeader x.states.val (putIndex x.start [] ++ rows x u)))

theorem bare (g : Bare.Game) :
    Bare.bits g ++ u = raw (Bare.attach g) u := by
  simp only [Bare.bits,raw,rows,Source.later,Driver.states,Bare.attach,positive,index,
    seq_bits,List.append_assoc,← putHeader_append,List.nil_append]
  rfl

def parsed := Pilot.st .done (rows x u) (push (putIndex x.start []) [])
  (push (Pilot.pair x.players.val x.atoms.val) []) x.players.val x.atoms.val x.states.val
  (indexWidth x.states.val) 0 (indexWidth x.states.val)

theorem parse :
    Local.run Pilot.prog (Pilot.time x) (Pilot.boot (raw x u)) = parsed x u ∧
    ∀ j, Pilot.prog.final (Local.run Pilot.prog j (Pilot.boot (raw x u))).pc = true ↔
      Pilot.time x ≤ j := by
  have g := Pilot.before (rows x u) x.players.val x.atoms.val x.states.val
    (putIndex x.start []) x.states.property (by simp [putIndex_length])
  exact Local.halt _ g rfl rfl rfl

def entry := Census.boot (rows x u) x.atoms.val x.players.val x.states.val (indexWidth x.states.val)
def counted := Census.done (rows x u) x.atoms.val x.players.val x.states.val
  (indexWidth x.states.val) x.game.copies.length

theorem count :
    Local.run Census.prog (Census.time x) (entry x u) = counted x u ∧
    ∀ j, Census.prog.final (Local.run Census.prog j (entry x u)).pc = true ↔
      Census.time x ≤ j := by
  have g := Census.before (parts x) u _ (Feed.fits x)
  have e : (parts x).flatMap Feed.raw ++ u = rows x u := by
    simp only [parts,List.flatMap_map,rows,Source.later,Driver.states]
    rfl
  have h : (parts x).length + Tags.volume (parts x) = x.game.copies.length := by
    rw [FiniteCGS.length_copies,GameBounds.count_eq]
    simp only [parts,List.length_map,List.length_finRange,Tags.volume,List.map_map]
    rfl
  dsimp only at g
  rw [e,h,show (parts x).length = x.states.val by simp [parts]] at g
  exact Local.halt _ g rfl rfl rfl

def preparation :=
  Pilot.time x + (cleanTime x.players.val x.atoms.val x.states.val (indexWidth x.states.val) +
    (Census.time x + (1 + (Gauge.widthTime x.game.copies.length +
      (1 + ((x.game.copies.length+1)+(x.states.val+1)))))))

theorem prepared :
    Local.run prog (preparation x) (boot (raw x u)) = directory (Driver.boot x u) := by
  have z : 0 < x.game.copies.length := by
    rw [FiniteCGS.length_copies,GameBounds.count_eq]
    have := x.states.property
    omega
  rw [preparation,boot,Local.add,Local.segment _ _ header headerStep (parse x u),
    Local.add,parsed,cleared _ _ _ _ _ _ (by simp [putIndex_length]),Local.add]
  change Local.run prog _ (Local.run prog _ (census (entry x u))) = _
  rw [Local.segment _ _ census censusStep (count x u),Local.add prog 1]
  exact initialize (rows x u) x.players.val x.atoms.val x.states.val
    (indexWidth x.states.val) x.game.copies.length z

end ATL.Encoding.Listed.Forward.Common.Restricted.Extract
