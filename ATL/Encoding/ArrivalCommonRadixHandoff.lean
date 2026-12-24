import ATL.Encoding.ArrivalCommonRadixJoin

/-! No caller-supplied command stream. The installed word contains
only a bare game and the arbitrary suffix returned at first halt. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Join
open Stack Pipeline.Finite

noncomputable instance : Cover (Local.Phase PC) where
  all := Cover.all.map Local.Phase.fetch ++ applyAll (Cover.all.map Local.Phase.commit)
  mem := by
    intro x
    cases x with
    | fetch q => exact List.mem_append_left _ (unary_mem _ q)
    | commit q ops => exact List.mem_append_right _ (apply_mem (unary_mem _ q) ops)

theorem finite : ∃ phases : List (Local.Phase PC), ∀ q, q ∈ phases :=
  ⟨Cover.all,Cover.mem⟩

def st (q : PC) (u v : Word) (p k n w d : Nat) : Local.State PC :=
  ⟨q,{ uniform [] with
    right := u, dst := v, usedPlayer := unary p, player := unary k,
    size := unary n, hits := unary w, width := unary d }⟩

variable (u v : Word) (p k n w d : Nat)

theorem labels :
    Local.run prog (p+1) (st .labels u v p k n w d) = st .players u v 0 k n w d := by
  induction p with
  | zero => rfl
  | succ p ih => exact ih

theorem players :
    Local.run prog (k+1) (st .players u v 0 k n w d) = st .volume u v 0 0 n w d := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem volume :
    Local.run prog (n+1) (st .volume u v 0 0 n w d) = st .address u v 0 0 0 w d := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem address :
    Local.run prog (w+1) (st .address u v 0 0 0 w d) = st .source u v 0 0 0 0 d := by
  induction w with
  | zero => rfl
  | succ w ih => exact ih

theorem source :
    Local.run prog (d+1) (st .source u v 0 0 0 0 d) =
      second u (RadixRow.waiting v []) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

variable (g : Bare.Game)

def handoff :=
  let n := (Bare.attach g).game.copies.length
  1 + ((g.atoms.val+1) + ((g.players.val+1) + ((n+1) +
    ((indexWidth n+1) + (indexWidth g.states.val+1)))))

theorem transfer :
    Local.run prog (handoff g) (first (Extract.result g u)) =
      second u (RadixRow.boot (Source.allRows (Bare.attach g))) := by
  let n := (Bare.attach g).game.copies.length
  unfold handoff
  dsimp only
  rw [Local.add prog 1]
  change Local.run prog _ (st .labels u (Driver.output (Bare.attach g))
    g.atoms.val g.players.val n (indexWidth n) (indexWidth g.states.val)) = _
  rw [Local.add,labels,Local.add,players,Local.add,volume,Local.add,address,source]
  rfl

def boot (s : Word) := first (Extract.boot s)
def result (tail bits : Word) : Local.State PC :=
  ⟨.done,{ uniform [] with right := tail, out := bits }⟩

def steps := Extract.steps g + (handoff g + RadixRow.steps (Source.allRows (Bare.attach g))) + 1

theorem complete :
    let z := boot (Bare.bits g ++ u)
    Local.run prog (steps g) z = result u (Source.dictionaryBits g) ∧
    ∀ j, prog.final (Local.run prog j z).pc = true ↔ steps g ≤ j := by
  intro z
  apply Local.halt prog (y := second u (RadixRow.result (Source.dictionaryBits g)))
  · have h := simulate u ⟨0,rfl⟩ (RadixRow.complete (Source.allRows (Bare.attach g)))
    rw [Source.dictionary_eq] at h
    unfold z boot
    rw [Local.add,Local.segment _ _ first firstStep (Extract.complete g u),Local.add,
      transfer,h]
  · rfl
  · rfl
  · rfl

theorem physical :
    let z := Local.install (boot (Bare.bits g ++ u))
    let t := 2*steps g
    Local.after prog t z = Local.install (result u (Source.dictionaryBits g)) ∧
    ∀ j, Local.stopped prog (Local.after prog j z).phase = true ↔ t ≤ j :=
  Local.physical prog (complete u g)

end ATL.Encoding.Listed.Forward.Common.Restricted.Join
