import ATL.Complexity.ATSVerifierCNF

/-! The three conjuncts are forced initial values, closure under
the synchronous update, and acceptance of all asserted final heads. -/
namespace ATL.Complexity.ATSVerifier
open Circular Encoding ATSClauses.CNF

variable {n a H p m : Nat} (M : Machine n a)

def Fulfills (v : Fin m → Bool) (c : List (Literal m)) :=
  ∃ l ∈ c, v l.1 = l.2

private theorem join (x y : Form m) (v : Fin m → Bool) :
    Holds (x ++ y) v ↔ Holds x v ∧ Holds y v := by
  constructor
  · intro h
    exact ⟨fun c h' => h c (List.mem_append_left _ h'),
      fun c h' => h c (List.mem_append_right _ h')⟩
  · rintro ⟨l,r⟩ c h
    exact (List.mem_append.mp h).elim (l c) (r c)

private theorem all_block {α : Type} {k : Nat} (c : Numbering α k)
    (f : α → List (Literal m)) (v : Fin m → Bool) :
    Holds (block c f) v ↔ ∀ i, Fulfills v (f i) := by
  constructor
  · intro h i
    exact h _ (List.mem_map.mpr ⟨c.encode i,List.mem_finRange _,by rw [c.decode_encode]⟩)
  · intro h x mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact h (c.decode i)

def read (v : Assignment n a H p) (j : Fin (p+1)) := v (witness n a H j)

def Mark (v : Assignment n a H p) (t : Fin (H+1)) (i : Index H) (x : Cell n a) :=
  v (fact p t i x) = true

def Initial (u : Word) (v : Assignment n a H p) :=
  ∀ i, Mark v 0 i (seed M p u i (read v (slot p u i)))

def Closed (v : Assignment n a H p) :=
  ∀ (t : Fin H) (i : Index H) (l c r : Cell n a),
    Mark v t.castSucc (left i) l → Mark v t.castSucc i c →
    Mark v t.castSucc (right i) r → Mark v t.succ i (M.localRule l c r)

def Accepts (v : Assignment n a H p) :=
  ∀ i x, Mark v (Fin.last H) i x → good M x = true

private theorem start_iff (u : Word) (v : Assignment n a H p) (b : Bool) (i : Index H) :
    Fulfills v (startClause M p u b i) ↔
      (read v (slot p u i) = b → Mark v 0 i (seed M p u i b)) := by
  simp only [Fulfills,startClause,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_or_imp,exists_eq_left,Mark,read]
  cases v (witness n a H (slot p u i)) <;> cases b <;> simp

private theorem step_iff (v : Assignment n a H p) (t : Fin H) (i : Index H)
    (l c r : Cell n a) :
    Fulfills v (stepClause M p (t,i,l,c,r)) ↔
      (Mark v t.castSucc (left i) l → Mark v t.castSucc i c →
      Mark v t.castSucc (right i) r → Mark v t.succ i (M.localRule l c r)) := by
  simp only [Fulfills,stepClause,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_or_imp,exists_eq_left,Mark]
  cases v (fact p t.castSucc (left i) l) <;>
    cases v (fact p t.castSucc i c) <;>
    cases v (fact p t.castSucc (right i) r) <;> simp

private theorem final_iff (v : Assignment n a H p) (i : Index H) (x : Cell n a) :
    Fulfills v (finalClause M p (i,x)) ↔
      (Mark v (Fin.last H) i x → good M x = true) := by
  simp only [Fulfills,finalClause,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_or_imp,exists_eq_left,Mark]
  cases v (fact p (Fin.last H) i x) <;> cases good M x <;> decide

theorem holds_iff (u : Word) (v : Assignment n a H p) :
    Holds (tableau M H p u) v ↔ Initial M u v ∧ Closed M v ∧ Accepts M v := by
  simp only [tableau,join,all_block,start_iff]
  constructor
  · rintro ⟨a₀,a₁,s,f⟩
    refine ⟨?_,fun t i l c r => (step_iff M v t i l c r).mp (s _),
      fun i x => (final_iff M v i x).mp (f _)⟩
    intro i
    cases e : read v (slot p u i)
    · exact a₀ i e
    · exact a₁ i e
  · rintro ⟨a',s,f⟩
    refine ⟨fun i e => e ▸ a' i,fun i e => e ▸ a' i,?_,?_⟩
    · rintro ⟨t,i,l,c,r⟩
      exact (step_iff M v t i l c r).mpr (s t i l c r)
    · rintro ⟨i,x⟩
      exact (final_iff M v i x).mpr (f i x)

end ATL.Complexity.ATSVerifier
