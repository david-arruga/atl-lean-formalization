import ATL.Complexity.ATSQueryNames

/-! MC-011. The SAT query works directly on one listed row.
A positive choice clause selects at least one proposal per player.
On coalition members, a selected incidence forbids a blocker for
its destination. On opponents, every incidence forbids it.
Each undesired state must be blocked by someone.
Multiple selected moves are harmless since choosing any one of
them can only weaken the restrictions on the blocking bits. -/
namespace ATL.Complexity.ATSQuery
open Encoding ATSClauses.CNF

variable {k p q : Nat} (r : Listed.Row k p q)
    (c : Fin k → Bool) (u : Fin q → Bool)

def chooseClause (a : Fin k) : List (Lit r) :=
  (List.finRange (r.moves a).length).map fun i => (pick r a i,true)

/-- An opponent's unit constraint is padded to two literals. -/
def incidence (a : Fin k) (i : Choice r a) (t : Fin q) : List (Lit r) :=
  [(block r a t,false),(if c a then pick r a i else block r a t,false)]

def player (a : Fin k) : Form (variables r) :=
  chooseClause r a :: (List.finRange (r.moves a).length).flatMap fun i =>
    ((r.moves a).get i).map (incidence r c a i)

def prevent (t : Fin q) : List (Lit r) :=
  (List.finRange k).map fun a => (block r a t,true)

def bad (u : Fin q → Bool) : List (Fin q) :=
  (List.finRange q).filter fun t => !u t

def formula : Form (variables r) :=
  ((List.finRange k).reverse.flatMap (player r c)) ++ (bad u).map (prevent r)

def Conflict (v : Assignment r) (a : Fin k) :=
  ∀ i t, r.allows a i t → v (block r a t) = true →
    c a = true ∧ v (pick r a i) = false

def Coverage (v : Assignment r) :=
  ∀ t, u t = false → ∃ a, v (block r a t) = true

private theorem incidence_iff (v : Assignment r) (a : Fin k) (i : Choice r a) (t : Fin q) :
    (∃ l ∈ incidence r c a i t, v l.1 = l.2) ↔
      (v (block r a t) = true → c a = true ∧ v (pick r a i) = false) := by
  cases h : c a <;> simp [incidence,h] <;> cases v (block r a t) <;> simp

theorem player_iff (v : Assignment r) (a : Fin k) :
    Holds (player r c a) v ↔ (∃ i, v (pick r a i) = true) ∧ Conflict r c v a := by
  constructor
  · intro h
    constructor
    · obtain ⟨l,m,e⟩ := h _ (List.mem_cons_self (a := chooseClause r a))
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      exact ⟨i,e⟩
    · intro i t hit
      apply (incidence_iff r c v a i t).mp
      exact h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨t,hit,rfl⟩⟩))
  · rintro ⟨⟨i,e⟩,g⟩ d hd
    rcases List.mem_cons.mp hd with rfl|m
    · exact ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,e⟩
    · obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp m
      obtain ⟨t,hit,rfl⟩ := List.mem_map.mp mem
      exact (incidence_iff r c v a j t).mpr (g j t hit)

theorem holds_iff (v : Assignment r) :
    Holds (formula r c u) v ↔
      (∀ a, ∃ i, v (pick r a i) = true) ∧ (∀ a, Conflict r c v a) ∧ Coverage r u v := by
  constructor
  · intro h
    have d (a : Fin k) := (player_iff r c v a).mp (fun y hy =>
      h _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,by simp,hy⟩)))
    refine ⟨fun a => (d a).1,fun a => (d a).2,?_⟩
    intro t ht
    obtain ⟨l,m,e⟩ := h (prevent r t) (List.mem_append_right _
      (List.mem_map.mpr ⟨t,by simp [bad,ht],rfl⟩))
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact ⟨a,e⟩
  · rintro ⟨sel,g,cov⟩ y hy
    rcases List.mem_append.mp hy with m|m
    · obtain ⟨a,_,e⟩ := List.mem_flatMap.mp m
      exact (player_iff r c v a).mpr ⟨sel a,g a⟩ y e
    · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp m
      obtain ⟨a,e⟩ := cov t (by simpa [bad] using mem)
      exact ⟨_,List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩,e⟩

end ATL.Complexity.ATSQuery
