import ATL.Encoding.ListedCertTest
import ATL.Model.ATSPredecessor

/-! MC-011. One positional witness per player, with harmless
padding for opponents. Index bounds are checked before accepting.
Every destination is tested using only its incidence in the listed
proposals. No product of menus is traversed. -/
namespace ATL.Encoding.Listed.Certificate
open Guarded
variable {k p q : Nat}

/-- A batch enumerates, evaluates and stores the bits. The final
fold charges three units per bit and one for the terminating case. -/
def every (f : Fin k → Bill Bool) : Bill Bool :=
  let t := batch f
  ⟨t.out.foldr (· && ·) true,t.cost+3*k+1⟩

theorem every_spec (f : Fin k → Bill Bool) :
    (every f).out = true ↔ ∀ a, (f a).out = true := by
  have v (xs : List (Fin k)) :
      ((xs.map fun a => (f a).out).foldr (· && ·) true) = true ↔ ∀ a ∈ xs, (f a).out = true := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih]
  simp only [every,batch_out,v,List.mem_finRange,forall_const]

theorem every_cost (f : Fin k → Bill Bool) :
    (every f).cost = sum (fun a => (f a).cost)+7*k+3 := by
  simp only [every,batch_cost]
  omega

variable (r : Row k p q) (c : Fin k → Bool) (u : Fin q → Bool) (w : Fin k → Nat)

def legal (a : Fin k) : Bill Bool :=
  let b := FromATS.count (r.moves a)
  ⟨decide (w a < b.out),b.cost+3⟩

def good := every (legal r w)

theorem good_spec : (good r w).out = true ↔ ∀ a, w a < (r.menus a).val := by
  simp only [good,every_spec,legal,FromATS.count_spec,decide_eq_true_eq,Row.menus]

/-- Three indexed reads for player mask, menu and witness. -/
def probe (t : Fin q) (a : Fin k) : Bill Bool :=
  let b := test (c a) (r.moves a) (w a) t
  ⟨b.out,b.cost+3⟩

def possibleNext (t : Fin q) := every (probe r c w t)

def safe (t : Fin q) : Bill Bool :=
  let b := possibleNext r c w t
  ⟨!b.out || u t,b.cost+3⟩

def verify : Bill Bool :=
  let a := good r w
  let b := every (safe r c u w)
  ⟨a.out && b.out,a.cost+b.cost+1⟩

theorem accepted :
    (verify r c u w).out = true ↔
      (∀ a, w a < (r.menus a).val) ∧ ∀ t, (possibleNext r c w t).out = true → u t = true := by
  have v (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
    cases x <;> cases y <;> decide
  simp only [verify,Bool.and_eq_true,good_spec,every_spec,safe,v]

theorem probe_spec (j : r.Profile) (t : Fin q) (a : Fin k) :
    (probe r c (values (d:=r.menus) j) t a).out = true ↔
      (c a = true → r.allows a (j a) t) ∧ ∃ i, r.allows a i t := by
  have b := test_spec (c a) (r.moves a) (j a).val t
  change (test (c a) (r.moves a) (j a).val t).out = true ↔ _
  rw [b]
  by_cases e : c a = true
  · rw [if_pos e,List.getElem?_eq_getElem (j a).isLt]
    constructor
    · rintro ⟨ys,h,m⟩
      cases h
      exact ⟨fun _ => m,j a,m⟩
    · rintro ⟨h,_⟩
      exact ⟨_,rfl,h e⟩
  · rw [if_neg e]
    constructor
    · rintro ⟨ys,h,m⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      exact ⟨fun z => False.elim (e z),i,m⟩
    · rintro ⟨_,i,h⟩
      exact ⟨_,List.get_mem (r.moves a) i,h⟩

end ATL.Encoding.Listed.Certificate
