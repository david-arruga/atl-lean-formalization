import ATL.Complexity.ATSStackOracleSweep

/-! A dispatch observes the current stack tops and takes exactly
one physical tick. Its query, if any, is the full abstract buffer.
The next sweep sees the precise continuation and the new buffer. -/
namespace ATL.Complexity.ATSStack.Oracle
open Listing Encoding
variable {Q K A I : Type} [Listing Q] [Listing K] [Listing A] [Listing I]
  {P : Table Q K A} (O : Word → Bool) {R : Program I K A}
  {w : Word} {x : Int} {t l : Nat} {s : ATSStack.State I K A}
  {r : State Q K A}

theorem dispatched (e : R.input = P.input) (a : R.Ready w t x s l)
    (live : P.answer r.control = none) (same : s.stacks = r.stacks) :
    let c := R.compile.run w t
    let d := deliver P O r
    let y := place c (ready r.control) r.buffer
    ATSOracleTape.tick (compile P) O y = place c (armed d.control d.edits) d.buffer ∧
      request P y = submitted P r := by
  let c := R.compile.run w t
  let y := c.tape c.head
  have top := a.valid 0 a.pos
  simp only [Int.ofNat_zero,Int.add_zero,same] at top
  have ins : (compile P).instruction (code (ready (K := K) (A := A) r.control)) y =
      dispatch y (issue P r) := by
    change micro P (read (code _)) _ = _
    rw [read_code,ready,micro,unpack P R e]
    unfold y c
    rw [a.head,top,← tops_eq]; rfl
  have ans : (compile P).answer (code (ready (K := K) (A := A) r.control)) = none := by
    change answer P (read (code _)) = _
    rw [read_code,ready,answer,live]
  have keep : (fun i => if i = c.head then y else c.tape i) = c.tape := by
    funext j
    split
    · subst j; rfl
    · rfl
  unfold y at ins keep
  change ATSOracleTape.tick (compile P) O (place c (ready r.control) r.buffer) =
      place c (armed (deliver P O r).control (deliver P O r).edits) (deliver P O r).buffer ∧
      request P (place c (ready r.control) r.buffer) = submitted P r
  simp only [request,ATSOracleTape.tick,ATSOracleTape.issue,place,ans,ins,deliver,submitted,live]
  cases issue P r with
  | ordinary q es b =>
    simp only [dispatch,respond,Motion.offset,Int.add_zero]
    exact ⟨congrArg (fun tape => (⟨⟨code (armed q es),c.head,tape⟩,
      r.buffer ++ b.toList⟩ : Physical Q K A)) keep,trivial⟩
  | ask l r' =>
    simp only [dispatch,respond]
    cases O r.buffer <;> exact ⟨rfl,trivial⟩

theorem observe_ready (P : Table Q K A) (c : Model I K A) (q : Q) (v : Word) :
    (compile P).answer (place c (ready q) v).work.control = P.answer q := by
  simp only [compile,place,read_code,ready,answer]

end ATL.Complexity.ATSStack.Oracle
