import ATL.Completeness.LocalTree

/-! Finite labelled trees of fixed branching degree. A pure strategy supplies
a choice at each interior node (hence at each history). Outcomes run all
the way to a leaf and include both endpoints. -/
namespace ATL

inductive LabelledTree (J L : Type) where
  | leaf (label : L)
  | fork (label : L) (children : J → LabelledTree J L)

namespace LabelledTree
variable {J L : Type}

def root : LabelledTree J L → L
  | .leaf s | .fork s _ => s

/-- Node-local choices of a strategy or a co-strategy. Every choice admits
an outcome and there is always a default choice for off-strategy subtrees. -/
structure Control (J : Type) where
  Choice : Type
  inhabited : Nonempty Choice
  allows : Choice → J → Prop
  live : ∀ c, ∃ j, allows c j

def Plan (C : Control J) : LabelledTree J L → Type
  | .leaf _ => Unit
  | .fork _ b => C.Choice × ((j : J) → Plan C (b j))

theorem plan_nonempty (C : Control J) (t : LabelledTree J L) : Nonempty (Plan C t) := by
  induction t with
  | leaf => exact ⟨()⟩
  | fork _ _ ih => exact ⟨Classical.choice C.inhabited, fun j => Classical.choice (ih j)⟩

def Outcome (C : Control J) : (t : LabelledTree J L) → Plan C t → List L → Prop
  | .leaf s, _, path => path = [s]
  | .fork s b, plan, path => ∃ j tail, C.allows plan.1 j ∧
      Outcome C (b j) (plan.2 j) tail ∧ path = s :: tail

theorem outcome_exists (C : Control J) (t : LabelledTree J L) (plan : Plan C t) :
    ∃ path, Outcome C t plan path := by
  induction t with
  | leaf s => exact ⟨[s], rfl⟩
  | fork s b ih =>
    obtain ⟨j, hj⟩ := C.live plan.1
    obtain ⟨tail, ht⟩ := ih j (plan.2 j)
    exact ⟨s :: tail, j, tail, hj, ht, rfl⟩

def Forces (C : Control J) (t : LabelledTree J L) (P : List L → Prop) :=
  ∃ plan : Plan C t, ∀ path, Outcome C t plan path → P path

@[simp] theorem forces_leaf (C : Control J) (s : L) (P : List L → Prop) :
    Forces C (.leaf s) P ↔ P [s] :=
  ⟨fun ⟨_, win⟩ => win [s] rfl, fun h => ⟨(), fun _ eq => eq ▸ h⟩⟩

/-- Glue the plans for the compatible children after a single root choice.
The continuation may depend on the complete profile observed at this node. -/
theorem forces_fork (C : Control J) (s : L) (b : J → LabelledTree J L) (P : List L → Prop) :
    Forces C (.fork s b) P ↔ ∃ m, ∀ j, C.allows m j →
      Forces C (b j) (fun tail => P (s :: tail)) := by
  classical
  constructor
  · rintro ⟨plan, h⟩
    exact ⟨plan.1, fun j hj => ⟨plan.2 j,
      fun tail ht => h _ ⟨j, tail, hj, ht, rfl⟩⟩⟩
  · rintro ⟨m, h⟩
    let cont (j) := if hj : C.allows m j then (h j hj).choose else Classical.choice (plan_nonempty C (b j))
    refine ⟨⟨m, cont⟩, ?_⟩
    rintro _ ⟨j, tail, hj, ht, rfl⟩
    exact (h j hj).choose_spec tail (by simpa [cont, hj] using ht)

variable {n k : Nat}
abbrev Profile (n k : Nat) := Fin n → Fin k
abbrev Move (A : Fin n → Prop) (k : Nat) := (a : Fin n) → A a → Fin k

/-- Maximum number of labels visited from the root to a leaf. Enumerating
all children through their profile indices makes this a finite maximum. -/
def height (hk : 0 < k) : LabelledTree (Profile n k) L → Nat
  | .leaf _ => 1
  | .fork _ b => 1 + ((List.finRange (k ^ n)).map
      (fun i => height hk (b (MoveTable.profileOfIndex hk i)))).max?.getD 0

theorem outcome_length_le_height (hk : 0 < k) (C : Control (Profile n k))
    (t : LabelledTree (Profile n k) L) (plan : Plan C t) {path} (h : Outcome C t plan path) :
    path.length ≤ height hk t := by
  induction t generalizing path with
  | leaf s => cases h; exact Nat.le_refl 1
  | fork s b ih =>
    obtain ⟨j, tail, _, ht, rfl⟩ := h
    have length := ih j (plan.2 j) ht
    let heights := (List.finRange (k ^ n)).map (fun i => height hk (b (MoveTable.profileOfIndex hk i)))
    have mem : height hk (b j) ∈ heights := List.mem_map.mpr
      ⟨MoveTable.childIndex j, List.mem_finRange _, congrArg (fun a => height hk (b a)) (MoveTable.profile_index hk j)⟩
    have bound := List.le_max?_getD_of_mem (k := 0) mem
    change tail.length + 1 ≤ 1 + heights.max?.getD 0
    omega

private abbrev arena (n k : Nat) (hk : 0 < k) := MoveTable.game n k hk

def coalition (hk : 0 < k) (A : Fin n → Prop) : Control (Profile n k) where
  Choice := Move A k
  inhabited := ⟨fun _ _ => ⟨0, hk⟩⟩
  allows := (arena n k hk).Compatible A none
  live := (arena n k hk).exists_completion A none

/-- A co-move replies to each candidate coalition move with a compatible
joint profile. Only profiles selected by that reply function are outcomes. -/
def response (hk : 0 < k) (A : Fin n → Prop) : Control (Profile n k) where
  Choice := (m : Move A k) → {j // (arena n k hk).Compatible A none m j}
  inhabited := ⟨fun m => ⟨((arena n k hk).exists_completion A none m).choose,
    ((arena n k hk).exists_completion A none m).choose_spec⟩⟩
  allows := fun reply j => ∃ m, (reply m).val = j
  live := fun reply => let m : Move A k := fun _ _ => ⟨0, hk⟩; ⟨(reply m).val, m, rfl⟩

theorem response_step (hk : 0 < k) (A : Fin n → Prop) (P : Profile n k → Prop) :
    (∃ r, ∀ j, (response hk A).allows r j → P j) ↔
      ∀ m : Move A k, ∃ j, (MoveTable.game n k hk).Compatible A none m j ∧ P j := by
  constructor
  · rintro ⟨r, hr⟩ m
    exact ⟨(r m).val, (r m).property, hr _ ⟨m, rfl⟩⟩
  · intro h
    exact ⟨fun m => ⟨(h m).choose, (h m).choose_spec.1⟩, fun _ ⟨m, eq⟩ =>
      eq ▸ (h m).choose_spec.2⟩

/-- Definition 32 at every interior node. The display function interprets
a label (for example an element of Γ) as a set of normal formulas. -/
def LocallyConsistent {Atom : Type} (hk : 0 < k)
    (display : L → NormalForm (Fin n) Atom → Prop) : LabelledTree (Profile n k) L → Prop
  | .leaf _ => True
  | .fork s b => NormalForm.LocalConditions (MoveTable.game n k hk) none (display s)
      (fun j => display (b j).root) ∧ ∀ j, LocallyConsistent hk display (b j)

end LabelledTree
end ATL
