import ATL.Complexity.ATSQueryCorrect

/-! MC-011. The local CNF has a meaning before validation.
Giving the full coalition an empty target asks for a full
profile with *no* common state. The answer is about a missing
intersection and must not be interpreted on a purported game. -/
namespace ATL.Complexity.ATSValidity
open Encoding Encoding.Guarded Encoding.Listed.Certificate ATSClauses.CNF

variable {k p q : Nat} (r : Listed.Row k p q)

def VoidRow := ∃ j : r.Profile, ∀ t, ¬ r.common j t

def Unambiguous := ∀ (j : r.Profile) (t u : Fin q),
  r.common j t → r.common j u → t = u

theorem separate : r.Valid ↔ ¬ VoidRow r ∧ Unambiguous r := by
  constructor
  · intro h
    constructor
    · rintro ⟨j,e⟩
      obtain ⟨t,a⟩ := h j
      exact e t ((a t).mpr rfl)
    · intro j t u left right
      obtain ⟨i,a⟩ := h j
      exact ((a _).mp left).trans ((a _).mp right).symm
  · rintro ⟨ex,uniq⟩ j
    have mem : ∃ t, r.common j t := by
      exact Classical.byContradiction fun d => ex ⟨j,fun t m => d ⟨t,m⟩⟩
    obtain ⟨t,e⟩ := mem
    exact ⟨t,fun u => ⟨fun h => uniq j u t h e,fun eq => eq.symm ▸ e⟩⟩

theorem all_choices (j : r.Profile) (t : Fin q) :
    (possibleNext r (fun _ => true) (values (d:=r.menus) j) t).out = true ↔ r.common j t := by
  rw [possibleNext,every_spec]
  constructor
  · exact fun g a => ((probe_spec r (fun _ => true) j t a).mp (g a)).1 rfl
  · exact fun h a => (probe_spec r (fun _ => true) j t a).mpr ⟨fun _ => h a,j a,h a⟩

theorem missing :
    Sat (ATSQuery.formula r (fun _ => true) (fun _ => false)) ↔ VoidRow r := by
  rw [ATSQuery.check_iff]
  constructor
  · rintro ⟨w,e⟩
    obtain ⟨legal,check⟩ := (accepted ..).mp e
    let j : r.Profile := fun a => ⟨w a,legal a⟩
    refine ⟨j,fun t ht => ?_⟩
    exact Bool.noConfusion (check t ((all_choices r j t).mpr ht))
  · rintro ⟨j,h⟩
    refine ⟨values (d:=r.menus) j,(accepted ..).mpr ⟨fun a => (j a).isLt,fun t ht => ?_⟩⟩
    exact False.elim (h t ((all_choices r j t).mp ht))

end ATL.Complexity.ATSValidity
