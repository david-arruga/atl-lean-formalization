import ATL.Encoding.ArrivalStackDriver

/-! The scheduler uses the fixed binary-stack rule in place of
high-level menu execution. It does not evaluate the cost specification. -/
namespace ATL.Encoding.Listed.Forward.Stack
open Wire.Pull.Header Slices Generate Tags
variable {k p : Nat}

def drive (u : Nat) : Counter → List (Prepared k p) → Word → Option Word
  | _,[],o => some o
  | c,y::ys,o => do
    let m := mark u c y.layer.words
    let z ← call (MenuControl.input y.row.menus) (Tape.stream m.1) (indexWidth u)
      (MenuControl.push y.row.labels.toList o)
    drive u m.2 ys z

theorem drive_eq (u : Nat) (c : Counter) (rs : List (Prepared k p)) (o : Word) :
    drive u c rs o = (MenuControl.drive u c rs o).1 := by
  induction rs generalizing c o with
  | nil => rfl
  | cons y ys ih =>
    rw [drive,MenuControl.drive,call_eq]
    dsimp only
    cases MenuControl.execute _ _ <;> first | rfl | exact ih _ _

def assemble (y : Generate.Ready) : Option Word :=
  let u := Generate.capacity y
  let i : Fin u.val := ⟨y.start.val,Nat.lt_of_lt_of_le y.start.isLt (Nat.le_add_right ..)⟩
  let before := Field.positive.bits y.players ++ Field.positive.bits y.atoms ++
    Field.positive.bits u ++ Field.positive.bits y.keys ++
    (Field.dest u.val).bits i ++ references y.keys.val (y.batches.map Prepared.row)
  (drive u.val (build y.keys.val) y.batches []).map fun d => before ++ d.reverse ++ y.query

def write (w : Word) := (Generate.parse w).bind assemble

theorem same (w : Word) : write w = (MenuControl.report w).1 := by
  rw [write,MenuControl.report]
  cases Generate.parse w with
  | none => rfl
  | some y => simp only [Option.bind_some,assemble,drive_eq,MenuControl.assemble]

theorem rejection (w : Word) : write w = none ↔ decodeGame w = none := by
  rw [same,MenuControl.rejection]

theorem success (w v : Word) (h : write w = some v) :
    v.length ≤ 9*w.length^3 ∧ MenuControl.ticks w ≤ 102*w.length^3 + w.length ∧
    ∃ (x : GameInput) (t : Shared.Table) (ok : (Shared.expand t).Valid),
      w = encodeGame x ∧ Shared.decode v = some t ∧ Shared.expand t = output x ∧
      (∃ R, x.game.toModel.AlternatingBisimulation ((output x).system (valid x)).toModel R ∧
        (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start (output x).start) ∧
      Wire.decideWord (Wire.encode (Shared.expand t)) = some x.check ∧
      ((Shared.expand t).system ok).toModel = (Shared.expand t).target.game.toModel := by
  rw [same] at h
  exact MenuControl.success w v h

end ATL.Encoding.Listed.Forward.Stack
