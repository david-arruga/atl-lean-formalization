import ATL.Encoding.ArrivalCommonLinear

/-! A fifteen-tape transducer on Bare.encode. Two Gauge calls compute
the index widths. Row calls are made with one unit on the local row
counter. The outer loop retains the actual remaining key count and
the accumulated reversed prefix, then reverses the complete output. -/
namespace ATL.Encoding.Listed.Forward.Common.Writer
open Stack Op

inductive PC where
  | players | labels | states | keys
  | gauge (first : Bool) (q : Gauge.PC)
  | saveCount | saveWidth | point | refs | copy | reset | clear | restore
  | dispatch | scan (q : Scanner.PC) | collect | reverse | done
  deriving Repr, DecidableEq

def project (s : Bank α) : Scanner.Bank α :=
  ⟨s.right,s.left,s.size,s.hits,s.pending,s.usedPlayer,s.usedAction,
    s.player,s.action,s.bits,s.dst,s.width,s.spent⟩

def inject (n o : α) (s : Scanner.Bank α) : Bank α :=
  ⟨n,s.trail,s.src,s.width,s.spent,s.players,s.labels,s.oldPlayers,
    s.oldLabels,s.buf,s.rows,s.actions,s.targets,s.out,o⟩

def send (b : Bool) := { idle with right := pop, out := push b }

def rule (q : PC) (s : Bank (Option Bool)) : PC × Bank Op :=
  let b := s.right.getD false
  match q with
  | .players =>
    if b then (q,{ send true with player := push true }) else (.labels,send false)
  | .labels =>
    if b then (q,{ send true with usedPlayer := push true }) else (.states,send false)
  | .states =>
    if b then (q,{ send true with menu := push true }) else (.gauge true .skip,send false)
  | .gauge f c =>
    if (Gauge.prog .source).final c then (if f then .saveCount else .point,idle)
    else
      let z := Gauge.rule .source c s
      (.gauge f z.1,z.2)
  | .saveCount =>
    if s.menu.isSome then (q,{ idle with menu := pop, bits := push true })
    else (.saveWidth,idle)
  | .saveWidth =>
    if s.width.isSome then (q,{ idle with width := pop, size := push true })
    else (.keys,idle)
  | .keys =>
    if b then (q,{ send true with menu := push true }) else (.gauge false .skip,send false)
  | .point =>
    if s.size.isSome then (q,{ send b with size := pop, spent := push true })
    else (.refs,idle)
  | .refs =>
    if s.bits.isSome then (.copy,{ idle with bits := pop }) else (.clear,idle)
  | .copy =>
    if s.width.isSome then (q,{ send b with width := pop, dst := push true })
    else (.reset,idle)
  | .reset =>
    if s.dst.isSome then (q,{ idle with dst := pop, width := push true })
    else (.refs,idle)
  | .clear =>
    if s.width.isSome then (q,{ idle with width := pop }) else (.restore,idle)
  | .restore =>
    if s.spent.isSome then (q,{ idle with spent := pop, width := push true })
    else (.dispatch,idle)
  | .dispatch =>
    if s.menu.isSome then (.scan .rows,{ idle with menu := pop, pending := push true })
    else (.reverse,idle)
  | .scan .done => (.collect,idle)
  | .scan c =>
    let z := Scanner.rule c (project s)
    (.scan z.1,inject keep keep z.2)
  | .collect =>
    match s.hits with
    | some v => (q,{ idle with hits := pop, out := push v })
    | none => (.dispatch,idle)
  | .reverse =>
    match s.out with
    | some v => (q,{ idle with out := pop, hits := push v })
    | none => (.done,idle)
  | .done => (q,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def embed (n : Nat) (o : Word) (x : Scanner.State) : Local.State PC :=
  ⟨.scan x.pc,inject (unary n) o x.store⟩

theorem scan_step (n : Nat) (o : Word) (x : Scanner.State) (h : x.pc ≠ .done) :
    Local.step prog (embed n o x) = embed n o (Scanner.step x) := by
  obtain ⟨q,b⟩ := x
  cases q <;> first | rfl | exact False.elim (h rfl)

theorem call (r : Row k p u) (n : Nat) (s o : Word) :
    Local.run prog (Scanner.rowTime r + 1)
      (embed n o (Scanner.boundary k p u 1 (Scanner.ordinary r ++ s) [])) =
      embed n o (Scanner.boundary k p u 0 s (Scanner.compact r) .done) := by
  let x := Scanner.boundary k p u 1 (Scanner.ordinary r ++ s) []
  have g : Scanner.run (Scanner.rowTime r + 1) x =
      Scanner.boundary k p u 0 s (Scanner.compact r) .done ∧
      ∀ i, (Scanner.run i x).pc = .done ↔ Scanner.rowTime r + 1 ≤ i := by
    simpa [Scanner.time,x] using Scanner.first [r] s []
  rw [← g.1]
  apply Local.trace prog (embed n o) (fun i => Scanner.run i x)
  intro i lt
  rw [scan_step _ _ _ (fun h => Nat.not_le_of_lt lt ((g.2 i).mp h)),Scanner.add i]
  rfl

end ATL.Encoding.Listed.Forward.Common.Writer
