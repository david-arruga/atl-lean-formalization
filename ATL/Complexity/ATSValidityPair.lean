import ATL.Complexity.ATSValidity

/-! MC-011. Two different states occur together in some complete
intersection iff every player has a *single* proposal containing
both. Test all pairs by scanning the actual listed proposals.
Repeated mentions and repeated proposals remain legal. -/
namespace ATL.Complexity.ATSValidity
open Encoding Encoding.Guarded Encoding.Listed.Certificate

variable {k p q : Nat} (t u : Fin q)

/-- Search for one proposal containing both states. The two
membership scans and three Boolean/list operations are charged
for each proposal, including empty proposals. -/
def both : List (List (Fin q)) → Bill Bool
  | [] => ⟨false,1⟩
  | ys :: xs =>
    let a := contains t ys
    let b := contains u ys
    let r := both xs
    ⟨(a.out && b.out) || r.out,a.cost+b.cost+r.cost+3⟩

theorem both_iff (xs : List (List (Fin q))) :
    (both t u xs).out = true ↔ ∃ ys ∈ xs, t ∈ ys ∧ u ∈ ys := by
  induction xs with
  | nil => simp [both]
  | cons ys xs ih => simp [both,contains_spec,ih]

theorem both_cost (xs : List (List (Fin q))) :
    (both t u xs).cost ≤ 6*(Listed.mass xs + xs.length)+1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons ys xs ih =>
    have a := contains_cost t ys
    have b := contains_cost u ys
    unfold Listed.mass at ih
    simp only [both,Listed.mass,List.map_cons,List.sum_cons,List.length_cons]
    omega

variable (r : Listed.Row k p q)

/-- Charge an indexed menu access, then test one player's options. -/
def localPair (a : Fin k) : Bill Bool :=
  let b := both t u (r.moves a)
  ⟨b.out,b.cost+1⟩

theorem local_iff (a : Fin k) :
    (localPair t u r a).out = true ↔ ∃ i, r.allows a i t ∧ r.allows a i u := by
  rw [localPair]
  dsimp only
  rw [both_iff]
  constructor
  · rintro ⟨ys,h,g⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨i,g⟩
  · rintro ⟨i,g⟩
    exact ⟨_,List.get_mem _ i,g⟩

def shared := every (localPair t u r)

theorem shared_iff :
    (shared t u r).out = true ↔ ∃ j : r.Profile, r.common j t ∧ r.common j u := by
  simp only [shared,every_spec,local_iff]
  constructor
  · intro h
    let j : r.Profile := fun a => Classical.choose (h a)
    exact ⟨j,fun a => (Classical.choose_spec (h a)).1,fun a => (Classical.choose_spec (h a)).2⟩
  · rintro ⟨j,a,b⟩ i
    exact ⟨j i,a i,b i⟩

def exclude : Bill Bool :=
  if t = u then ⟨true,2⟩ else
    let h := shared t u r
    ⟨!h.out,h.cost+3⟩

theorem exclude_iff :
    (exclude t u r).out = true ↔ ∀ j : r.Profile, r.common j t → r.common j u → t = u := by
  by_cases e : t = u
  · simp [exclude,e]
  · simp [exclude,e,← Bool.not_eq_true,shared_iff]

def unique := every (fun t => every (fun u => exclude t u r))

theorem unique_iff : (unique r).out = true ↔ Unambiguous r := by
  simp only [unique,every_spec,exclude_iff]
  exact ⟨fun h j t u => h t u j,fun h t u j => h j t u⟩

end ATL.Complexity.ATSValidity
