import ATL.Model.HennessyMilner

/-! Characterization for a chosen family of coalitions on image-finite CGSs.
A singleton family and a family closed under complements need not agree. -/
namespace ATL.Model
variable {Agent Atom S T : Type}
variable (M : Model Agent S Atom) (N : Model Agent T Atom)
variable (F : (Agent → Prop) → Prop)

structure BisimulationFor (R : S → T → Prop) : Prop where
  atoms : ∀ ⦃s t⦄, R s t → ∀ p, M.label s p ↔ N.label t p
  forth : ∀ C, F C → M.MatchesFor N.toGame R C
  back : ∀ C, F C → N.MatchesFor M.toGame (fun t s => R s t) C

theorem BisimulationFor.agree {R : S → T → Prop} (b : M.BisimulationFor N F R)
    {s t} (h : R s t) : M.AgreeOn N (Formula.SupportedBy F F) s t := by
  intro f ok
  exact ⟨ok.transfer b.atoms b.forth b.back h,
         ok.transfer (R := fun y x => R x y) (fun {_ _} hr p => (b.atoms hr p).symm)
           b.back b.forth h⟩

def restrictedNext : BooleanFragment Agent Atom where
  mem f := f.NextOnly ∧ f.SupportedBy F F
  atom _ := ⟨trivial, trivial⟩
  neg h := h
  disj h k := ⟨⟨h.1, k.1⟩, h.2, k.2⟩

theorem restrictedNext_bisimulation (left : M.ImageFinite) (right : N.ImageFinite) :
    M.BisimulationFor N F (M.AgreeOn N (restrictedNext F).mem) where
  atoms {_ _} h p := h (.atom p) ⟨trivial, trivial⟩
  forth C hc := by
    intro s t h m
    exact match_for_of_fragment M N (restrictedNext F) left right C
      (fun f hf => (h (.next C f) ⟨hf.1, hc, hf.2⟩).mp) m
  back C hc := by
    intro t s h m
    obtain ⟨k, hits⟩ := match_for_of_fragment N M (restrictedNext F) right left C
      (s := t) (t := s) (fun f hf => (h (.next C f) ⟨hf.1, hc, hf.2⟩).mpr) m
    refine ⟨k, fun u hu => ?_⟩
    obtain ⟨v, hv, rev⟩ := hits u hu
    exact ⟨v, hv, fun f hf => (rev f hf).symm⟩

theorem restrictedNext_iff_bisimilar (left : M.ImageFinite) (right : N.ImageFinite)
    (s : S) (t : T) : M.AgreeOn N (restrictedNext F).mem s t ↔
      ∃ R, M.BisimulationFor N F R ∧ R s t := by
  refine ⟨fun h => ⟨_, restrictedNext_bisimulation M N F left right, h⟩, ?_⟩
  rintro ⟨_, b, h⟩ f hf
  exact b.agree M N F h f hf.2

theorem supported_iff_bisimilar (left : M.ImageFinite) (right : N.ImageFinite)
    (s : S) (t : T) : M.AgreeOn N (Formula.SupportedBy F F) s t ↔
      ∃ R, M.BisimulationFor N F R ∧ R s t := by
  refine ⟨fun h => (restrictedNext_iff_bisimilar M N F left right s t).mp
    (fun f hf => h f hf.2), ?_⟩
  rintro ⟨_, b, h⟩
  exact b.agree M N F h

theorem unrestricted_iff (R : S → T → Prop) :
    M.BisimulationFor N (fun _ => True) R ↔ M.AlternatingBisimulation N R := by
  exact ⟨fun b => ⟨b.atoms, fun {_ _} h C => b.forth C trivial h,
    fun {_ _} h C => b.back C trivial h⟩,
    fun b => ⟨b.atoms, fun C _ => b.forth.forCoalition C, fun C _ => b.back.forCoalition C⟩⟩

end ATL.Model
