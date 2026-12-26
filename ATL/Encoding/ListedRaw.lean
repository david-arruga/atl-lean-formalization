import ATL.Encoding.ListedSetRows

/-! MC-011. A singleton intersection for each complete profile does
not ensure that every state in a partial intersection can occur. The
proposals are the same in both states. The atom marks only state zero. -/
namespace ATL.Encoding.Listed.Raw

def row (s : Fin 2) : Row 2 1 2 where
  labels := #v[decide (s = 0)]
  moves a := [if a = 0 then [0,1] else [0]]
  positive _ := Nat.succ_pos _

def x : Source where
  players := ⟨2,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨2,by decide⟩
  start := 1
  rows := row
  formula := .next #v[true,false] (.atom 0)

theorem valid : x.Valid := x.valid_iff.mp (by decide)

theorem reduced : Sets.Reduced x := by
  change ∀ s a, Sets.Simple ((row s).moves a)
  intro s a
  simp only [row]
  split <;> simp [Sets.Simple]

def P : IndexedATS (Fin 2) (Fin 2) (Fin 1) := x.system valid
def C (a : Fin 2) := a = 0
def U (t : Fin 2) := t = 0

/-- Player one excludes state one from every full intersection. -/
theorem real (s : Fin 2) (j : ∀ a, P.Choice s a) : P.resolve s j = 0 := by
  have h := (P.singleton s j _).mpr rfl 1
  have hit : ∀ (i : Fin 1) (t : Fin 2), t ∈ [[0]].get i → t = 0 := by decide
  exact hit (j 1) _ h

theorem cpre (s : Fin 2) : P.toModel.cpre C U s :=
  ⟨fun _ _ => (0 : Fin 1),fun j _ => real s j⟩

theorem mask : InputFormula.members #v[true,false] = C := by
  funext a
  apply propext
  unfold InputFormula.members C
  decide +revert

theorem marked : P.toModel.Satisfies (.atom 0) = U := by
  funext t
  change (decide (t = 0) = true) = (t = 0)
  exact propext decide_eq_true_iff

theorem next (s : Fin 2) : P.toModel.Satisfies x.formula.decode s := by
  change P.toModel.Satisfies (.next (InputFormula.members #v[true,false]) (.atom 0)) s
  rw [mask,Model.satisfies_next_iff_cpre,marked]
  exact cpre s

theorem checked : x.compile.map modelCheck = some true :=
  (x.check_compiled valid).mpr (next x.start)

/-- Player zero always proposes both states. State one disproves
inclusion in U even though no response can reach it. -/
theorem raw (s : Fin 2) :
    ∀ m, ¬∀ t, P.contains C s m t → U t := by
  intro m h
  apply (show ¬U 1 by unfold U; decide)
  apply h 1
  intro a ha
  change a = 0 at ha
  subst a
  have hit : ∀ i : Fin 1, (1 : Fin 2) ∈ [[0,1]].get i := by decide
  exact hit (m 0 rfl)

theorem counterexample :
    x.Valid ∧ Sets.Reduced x ∧ C 0 ∧ ¬ C 1 ∧
    P.toModel.cpre C U x.start ∧ P.toModel.Satisfies x.formula.decode x.start ∧
    (∀ m, ¬∀ t, P.contains C x.start m t → U t) :=
  ⟨valid,reduced,rfl,by unfold C; decide,cpre _,next _,raw _⟩

end ATL.Encoding.Listed.Raw
