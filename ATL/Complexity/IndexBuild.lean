import ATL.Complexity.IndexMemory

/-! Recover the exact forward and reverse lists of the counter solver,
not just equality of their underlying edge relations. -/
namespace ATL.Complexity.IndexBuild
open IndexMemory Attractor.Indexed WorklistMap
variable {n : Nat}
structure Store where
  out : Rows
  incoming : Rows

def wipe (s : Store) (i : Nat) : Store := ⟨clear s.out i,clear s.incoming i⟩
def install (s : Store) (j u v : Nat) : Store :=
  ⟨push s.out j u v,push s.incoming j v u⟩

def init (s : Store) : Nat → Store
  | 0 => s
  | i+1 => init (wipe s i) i

theorem zero (s : Store) (k i : Nat) :
    let t := init s k
    t.out.head i = (if i < k then 0 else s.out.head i) ∧
    t.out.degree i = (if i < k then 0 else s.out.degree i) ∧
    t.incoming.head i = (if i < k then 0 else s.incoming.head i) ∧
    t.incoming.degree i = (if i < k then 0 else s.incoming.degree i) := by
  induction k generalizing s with
  | zero => simp [init]
  | succ k ih =>
    rw [init]
    obtain ⟨a,b,c,d⟩ := ih (wipe s k)
    dsimp only
    rw [a,b,c,d]
    simp only [wipe,clear,put]
    by_cases h : i < k
    · simp [h,show i < k+1 by omega]
    · by_cases e : i = k
      · subst i; simp
      · simp [h,e,show ¬ i < k+1 by omega]

def Correct (s : Store) (es : Edges n) :=
  Represents s.out es.length (build es).succ ∧
  Represents s.incoming es.length (build es).pred

theorem empty (s : Store) : Correct (init s n) ([] : Edges n) := by
  constructor <;> intro i <;> have h := zero s n i.val <;>
    simp [i.isLt] at h <;>
    simp [build,Graph.succ,Graph.pred,Attractor.Indexed.read,Chain,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem outgoing (es : Edges n) (u v : Fin n) :
    (build ((u,v) :: es)).succ = add (build es).succ u v := by
  funext i
  change ((build es).outgoing.set u.val (v :: (build es).succ u))[i.val] = _
  by_cases e : i = u
  · subst i; simp [add]
  · have ne : u.val ≠ i.val := fun h => e (Fin.ext h.symm)
    simp [add,e,ne,Graph.succ,Attractor.Indexed.read]

theorem incoming (es : Edges n) (u v : Fin n) :
    (build ((u,v) :: es)).pred = add (build es).pred v u := by
  funext i
  change ((build es).incoming.set v.val (u :: (build es).pred v))[i.val] = _
  by_cases e : i = v
  · subst i; simp [add]
  · have ne : v.val ≠ i.val := fun h => e (Fin.ext h.symm)
    simp [add,e,ne,Graph.pred,Attractor.Indexed.read]

def load (s : Store) : Edges n → Store
  | [] => s
  | (u,v) :: es => install (load s es) (es.length+1) u.val v.val

theorem correct (s : Store) (es : Edges n) : Correct (load (init s n) es) es := by
  induction es with
  | nil => exact empty s
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    rw [load,Correct,outgoing,incoming]
    exact ⟨IndexMemory.insert ih.1 u v,IndexMemory.insert ih.2 v u⟩

end ATL.Complexity.IndexBuild
