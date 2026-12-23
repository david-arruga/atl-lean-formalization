import ATL.Encoding.ArrivalCommonMarkerHalt

/-! Plug the delayed copy into the existing physical pipeline. No
additional tape is needed and the original first halt stays observable. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker

structure System where
  core : Pipeline.System
  tape : Physical.Tape
  phase : Option PC

def start (w : Word) : System := ⟨Pipeline.start w,Physical.place [],none⟩

def store (a : Pipeline.System) (x : Pair) : System :=
  ⟨{a with extras := {a.extras with hits := x.source}},x.dest,some x.pc⟩

def tick (x : System) : System :=
  match x.phase with
  | none =>
    if Pipeline.halted x.core then {x with phase := some .start}
    else {x with core := Pipeline.tick x.core}
  | some q => store x.core (step ⟨q,x.core.extras.hits,x.tape⟩)

def after : Nat → System → System
  | 0,x => x
  | n+1,x => after n (tick x)

theorem splitTime (m n : Nat) (x : System) :
    after (m+n) x = after n (after m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,after,ih]; rfl

theorem upstream (g : Bare.Game) (i : Nat) (hi : i ≤ Pipeline.time g) :
    after i (start (Bare.bits g)) =
      ⟨Pipeline.run i (Pipeline.start (Bare.bits g)),Physical.place [],none⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [splitTime i,ih (by omega),Pipeline.add i,after,after,tick]
    have h := (Pipeline.physical g).2 i
    simp only [h,if_neg (by omega : ¬ Pipeline.time g ≤ i)]
    rfl

def ready (g : Bare.Game) := Pipeline.run (Pipeline.time g) (Pipeline.start (Bare.bits g))

theorem switch (x : Pipeline.System) (w : Word) (h : x.extras.hits = Physical.place w)
    (e : Pipeline.halted x = true) :
    tick ⟨x,Physical.place [],none⟩ = store x (boot w) := by
  simp only [tick,e,if_true,store,boot,← h]

theorem handoff (g : Bare.Game) :
    after (Pipeline.time g + 1) (start (Bare.bits g)) =
      store (ready g) (boot (encode (compact g))) := by
  rw [splitTime,upstream _ _ (Nat.le_refl _)]
  exact switch _ _ (Pipeline.physical g).1
    (((Pipeline.physical g).2 _).mpr (Nat.le_refl _))

theorem downstream (x : Pipeline.System) (a : Pair) (n : Nat) :
    after n (store x a) = store x (run n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [after,run]
    exact ih (step a)

def time (g : Bare.Game) := Pipeline.time g + 1 + ticks (encode (compact g))

theorem physical (g : Bare.Game) :
    let x := start (Bare.bits g)
    (after (time g) x).tape = located (encode (compact g)) 0 ∧
      ∀ n, (after n x).phase = some .done ↔ time g ≤ n := by
  intro x
  constructor
  · unfold x time
    rw [splitTime,handoff,downstream,(first_halt _).1]
    rfl
  · intro n
    by_cases h : n ≤ Pipeline.time g
    · unfold x time
      rw [upstream g n h]
      simp; omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show Pipeline.time g + 1 ≤ n by omega)
      unfold x time
      rw [splitTime,handoff,downstream,Nat.add_le_add_iff_left]
      simp only [store,Option.some.injEq]
      exact (first_halt _).2 j

theorem shorter (g : Bare.Game) : time g + 3 = LinearOutput.time g := by
  have two : 2 ≤ (encode (compact g)).length := by rw [length]; omega
  have h := (saving _ two).2
  unfold time LinearOutput.time
  omega

theorem comparison (g : Bare.Game) :
    let w := encode (compact g)
    let x := start (Bare.bits g)
    (after (time g) x).tape = located w 0 ∧
    (∀ n, (after n x).phase = some .done ↔ time g ≤ n) ∧
    time g + 3 ≤ 1379 * N g ^ 3 ∧
    Minimum.Renamed g w ∧
    (∀ v n, Minimum.Renamed g v → Travel (Physical.place []) n (located v 0) →
      ticks w ≤ n+1) ∧
    ∃ (ok : (Bare.expand (restore (compact g))).Valid), ∃ R,
      (Bare.attach g).game.toModel.AlternatingBisimulation
        ((Bare.expand (restore (compact g))).system ok).toModel R ∧
      (∀ s, ∃ t, R s t) ∧ (∀ t, ∃ s, R s t) ∧ R g.start (compact g).start := by
  intro w x
  have two : 2 ≤ w.length := by unfold w; rw [length]; omega
  refine ⟨(physical g).1,(physical g).2,(shorter g).symm ▸ LinearOutput.cubic g,
    (Minimum.renamed_minimum g).1,?_,(LinearOutput.comparison g).2.2.2.2.2.2.2.2⟩
  intro v n ok h
  rw [(saving _ two).1]
  exact Nat.add_le_add_right ((optimum g).2.2.2 v n ok h) 1

end ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
