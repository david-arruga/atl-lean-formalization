import ATL.Encoding.ArrivalAssemble

/-! The writer consumes a binary word, validates it, then copies the
transition slices and query. No typed successor lookup occurs in this path. -/
namespace ATL.Encoding.Listed.Forward.Slices

def report (w : Word) : Option Word × Nat × Nat :=
  match parse w with
  | none => (none,0,0)
  | some y =>
    let r := assemble y
    (some r.bits,r.cells,r.reads)

theorem equivalence (w : Word) : report w = Cache.report w := by
  rw [report,parse_eq,Cache.report]
  cases decodeGame w with
  | none => rfl
  | some x =>
    simp only [Option.map_some,assemble_eq,Cache.table]

theorem rejection (w : Word) : (report w).1 = none ↔ decodeGame w = none := by
  rw [equivalence,Cache.erase,Shared.write]
  simp

theorem costs (w : Word) :
    (GameCost.scan w).2 ≤ w.length+1 ∧
    (report w).2.1 ≤ w.length^2 ∧ (report w).2.2 ≤ w.length^3 ∧
    (∀ v, (report w).1 = some v → v.length ≤ 9*w.length^3) := by
  rw [equivalence]
  obtain ⟨a,b,c,_⟩ := Cache.all_words w
  exact ⟨(GameCost.validation w).2,a,b,c⟩

theorem success (x : GameInput) :
    let w := encodeGame x
    (GameCost.scan w).2 ≤ w.length ∧
    (report w).2.1 ≤ (x.players.val+1)*x.game.transitionCount ∧
    (report w).2.2 ≤ x.players.val*Direct.tests x ∧
    (report w).1 = some (Shared.encode (Shared.pack x)) := by
  dsimp only
  have ok : GameCost.answer (GameCost.scan (encodeGame x)) = true := by
    rw [(GameCost.validation _).1,decodeGame_encode]
    rfl
  rw [equivalence,Cache.report,decodeGame_encode]
  exact ⟨GameCost.valid_bound ok,Cache.generated x,Cache.reads_le x,
    congrArg (fun t => some (Shared.encode t)) (Cache.table x)⟩

/-- On success, recover the original pointed game, the parsed table,
global coverage, the distinguished pair and the query answer. -/
theorem endpoint (w v : Word) (h : (report w).1 = some v) :
    ∃ (x : GameInput) (t : Shared.Table) (ok : (Shared.expand t).Valid),
      w = encodeGame x ∧ Shared.decode v = some t ∧ Shared.expand t = output x ∧
      (∃ R, x.game.toModel.AlternatingBisimulation ((output x).system (valid x)).toModel R ∧
        (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start (output x).start) ∧
      Wire.decideWord (Wire.encode (Shared.expand t)) = some x.check ∧
      ((Shared.expand t).system ok).toModel = (Shared.expand t).target.game.toModel := by
  rw [equivalence,Cache.erase,Shared.write,Option.map_eq_some_iff] at h
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x,Shared.pack x,valid x,(decodeGame_iff ..).mp hx,(Shared.decode_iff ..).mpr rfl,
    Shared.expansion x,cover x,answer x,Source.same_model _ _⟩

end ATL.Encoding.Listed.Forward.Slices
