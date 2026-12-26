import ATL.Satisfiability.TreeFixedPoint

/-! A Boolean pair solver. The input supplies a transition evaluator,
so the exponentially large DNF need never be materialized. -/
namespace ATL.AlternatingTree
variable {L Q : Type} {d : Nat}

structure Data (L Q : Type) (d : Nat) where
  states : List Q
  alphabet : List L
  start : Q
  good : Q → Bool
  test : Q → L → Table Q d → Bool

namespace Data
variable (D : Data L Q d) [DecidableEq Q]

def validB (c : Cell Q) :=
  c.onSet.all (fun q => D.states.contains q) &&
    c.waitSet.all (fun q => c.onSet.contains q && !D.good q)

def legalB (c : Cell Q) (a : L) (t : Table Q d) :=
  c.onSet.all (fun q => D.test q a t) &&
    t.all (fun z => c.onSet.contains z.1 && D.states.contains z.2.2)

def sendB (c : Cell Q) (t : Table Q d) (i : Fin d) : Cell Q :=
  let track := if c.waitSet.isEmpty then c.onSet else c.waitSet
  ⟨D.states.filter (fun y => c.onSet.any fun q => t.contains (q,i,y)),
    D.states.filter (fun y => !D.good y && track.any fun q => t.contains (q,i,y))⟩

def same (c b : Cell Q) :=
  (c.onSet.all b.onSet.contains && b.onSet.all c.onSet.contains) &&
    (c.waitSet.all b.waitSet.contains && b.waitSet.all c.waitSet.contains)

def member (xs : List (Cell Q)) (c : Cell Q) := xs.any (same c)

def preB (ys : List (Cell Q)) (c : Cell Q) :=
  (choices D.states D.alphabet d).any fun act =>
    D.legalB c act.1 act.2 &&
      (List.finRange d).all (fun i => member ys (D.sendB c act.2 i))

def domain := (Cell.codes D.states).filter D.validB

/-- A table per phase. Compute the next row from shared lists. A
nonclear position must send every child into both tables. -/
def phases (xs : List (Cell Q)) : Nat → List (Cell Q)
  | 0 => D.domain.filter (fun c => c.waitSet.isEmpty && D.preB xs c)
  | k+1 =>
    let previous := phases xs k
    let both := xs.filter (member previous)
    D.domain.filter (fun c => D.preB (if c.waitSet.isEmpty then xs else both) c)

def rounds : Nat → List (Cell Q)
  | 0 => D.domain
  | k+1 =>
    let xs := rounds k
    let approved := D.phases xs (3 ^ D.states.length)
    xs.filter (member approved)

def nonemptyB := member (D.rounds (3 ^ D.states.length)) ⟨[D.start],[]⟩

structure Represents (M : Machine L Q d) : Prop where
  states : D.states = M.states
  alphabet : D.alphabet = M.alphabet
  start : D.start = M.start
  good : ∀ q, D.good q = true ↔ M.accepting q
  test : ∀ q a t, D.test q a t = true ↔ Satisfies (M.transition q a) (family t q)

variable {D} {M : Machine L Q d}

theorem clear_iff (c : Cell Q) : c.waitSet.isEmpty = true ↔ c.view.clear := by
  simp [Pair.clear,Cell.view,List.isEmpty_iff]
  cases c.waitSet with
  | nil => simp
  | cons x l => simp; exact ⟨x,by simp⟩

theorem same_iff (c b : Cell Q) : same c b = true ↔ c.view = b.view := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨a,u⟩,h,k⟩
    exact Cell.extensional (fun q => ⟨a q,u q⟩) (fun q => ⟨h q,k q⟩)
  · intro e
    have a (q) : q ∈ c.onSet ↔ q ∈ b.onSet := Iff.of_eq (congrArg (fun x => x.active q) e)
    have h (q) : q ∈ c.waitSet ↔ q ∈ b.waitSet := Iff.of_eq (congrArg (fun x => x.due q) e)
    exact ⟨⟨fun q => (a q).mp,fun q => (a q).mpr⟩,fun q => (h q).mp,fun q => (h q).mpr⟩

def denotes (xs : List (Cell Q)) (p : Pair Q) := ∃ c ∈ xs, c.view = p

theorem member_iff (xs : List (Cell Q)) (c : Cell Q) :
    member xs c = true ↔ denotes xs c.view := by
  simp only [member,List.any_eq_true,same_iff,denotes]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

omit [DecidableEq Q] in
theorem filter_iff (xs : List (Cell Q)) (test : Cell Q → Bool) (R : Pair Q → Prop)
    (correct : ∀ c ∈ xs, test c = true ↔ R c.view) (p : Pair Q) :
    denotes (xs.filter test) p ↔ denotes xs p ∧ R p := by
  constructor
  · rintro ⟨c,m,rfl⟩
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    exact ⟨⟨c,a,rfl⟩,(correct c a).mp b⟩
  · rintro ⟨⟨c,m,rfl⟩,h⟩
    exact ⟨c,List.mem_filter.mpr ⟨m,(correct c m).mpr h⟩,rfl⟩

namespace Represents
variable (h : D.Represents M)
include h

theorem valid (c : Cell Q) : D.validB c = true ↔ M.valid c.view := by
  simp [validB,Machine.valid,Cell.view,List.all_eq_true,h.states,← h.good]

theorem legal (c : Cell Q) (a : L) (t : Table Q d) :
    D.legalB c a t = true ↔ M.legal c.view a (family t) := by
  simp only [legalB,Machine.legal,Bool.and_eq_true,List.all_eq_true,h.test,
    List.contains_iff_mem,Cell.view,h.states,family]
  exact and_congr_right fun _ => ⟨fun k q z => k (q,z),fun k z => k z.1 z.2⟩

theorem send (c : Cell Q) (a : L) (t : Table Q d) (i : Fin d)
    (b : M.legal c.view a (family t)) :
    (D.sendB c t i).view = M.send c.view (family t) i := by
  have track (q : Q) :
      q ∈ (if c.waitSet.isEmpty then c.onSet else c.waitSet) ↔ c.view.track q := by
    split
    · rename_i e
      have u := (clear_iff c).mp e
      exact ⟨fun m => .inr ⟨u,m⟩,fun z => ((Or.resolve_left z (u q))).2⟩
    · rename_i e
      exact ⟨Or.inl,fun z => z.resolve_right fun m => e ((clear_iff c).mpr m.1)⟩
  apply Cell.extensional
  · intro y
    change y ∈ (D.sendB c t i).onSet ↔ ∃ q, c.view.active q ∧ family t q (i,y)
    simp only [sendB,List.mem_filter,List.any_eq_true,List.contains_iff_mem,h.states]
    exact and_iff_right_of_imp fun ⟨q,_,m⟩ => (b.2 q (i,y) m).2
  · intro y
    change y ∈ (D.sendB c t i).waitSet ↔ ¬ M.accepting y ∧ ∃ q, c.view.track q ∧ family t q (i,y)
    simp only [sendB,List.mem_filter,List.any_eq_true,List.contains_iff_mem,h.states,track,
      Bool.and_eq_true,Bool.not_eq_true',← h.good,Bool.not_eq_true]
    exact and_iff_right_of_imp fun ⟨_,q,_,m⟩ => (b.2 q (i,y) m).2

end Represents
end Data
end ATL.AlternatingTree
