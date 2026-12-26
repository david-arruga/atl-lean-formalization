import ATL.Complexity.ATSClauses
import ATL.Encoding.GuardedCube

/-! MC-011. Enumerate the named states and materialize their
proposals. Each root test inspects only the three positions in
one clause. The output has no valuation-sized list. -/
namespace ATL.Complexity.ATSClauses
open Encoding.Guarded
variable {m n : Nat} (x : Instance m n)

def patterns : List Pattern := Cube.vertices 3

theorem eight : patterns.length = 8 := Cube.vertices_length _

theorem all_patterns (v : Pattern) : v ∈ patterns := Cube.vertices_mem v

def states (n : Nat) : List (State n) :=
  none :: (List.finRange n).flatMap fun j => patterns.map fun b => some (j,b)

theorem states_length (n : Nat) : (states n).length = 8*n+1 := by
  have h (xs : List (Fin n)) :
      (xs.flatMap fun j => patterns.map fun b => (some (j,b) : State n)).length = 8*xs.length := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,eight,List.length_cons,Nat.mul_succ]
      omega
  rw [states,List.length_cons,h,List.length_finRange]

theorem all_states (s : State n) : s ∈ states n := by
  cases s with
  | none => exact .head _
  | some z =>
    exact .tail _ (List.mem_flatMap.mpr ⟨z.1,List.mem_finRange _,
      List.mem_map.mpr ⟨z.2,all_patterns _,rfl⟩⟩)

def bit : (a : Player m) → Action n a → State n → Bool
  | _,_,none => false
  | none,j,some (l,_) => l == j
  | some a,v,some (l,b) =>
    (List.finRange 3).all fun i => (x.clause l i).1 != a || b i == v

theorem bit_iff (a : Player m) (v : Action n a) (t : State n) :
    bit x a v t = true ↔ permits x a v t := by
  cases t with
  | none => cases a <;> simp [bit,permits]
  | some z =>
    obtain ⟨l,b⟩ := z
    cases a with
    | none => exact beq_iff_eq
    | some a =>
      change Bool at v
      simp only [bit,permits,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
      exact ⟨fun h i e => (h i).resolve_left (fun f => f e),fun h i => by
        by_cases e : (x.clause l i).1 = a
        · exact Or.inr (h i e)
        · exact Or.inl e⟩

def list (s : State n) (a : Player m) (v : Action n a) : List (State n) :=
  match s with
  | none => (states n).filter (bit x a v)
  | some _ => [s]

theorem list_iff (s : State n) (a : Player m) (v : Action n a) (t : State n) :
    t ∈ list x s a v ↔ (system x).allows s a v t := by
  cases s with
  | none => rw [list,List.mem_filter]; exact and_iff_right (all_states t) |>.trans (bit_iff x a v t)
  | some z => exact List.mem_singleton

def actions (n : Nat) : (a : Player m) → List (Action n a)
  | none => List.finRange n
  | some _ => [false,true]

theorem all_actions (a : Player m) (v : Action n a) : v ∈ actions n a := by
  cases a with
  | none => exact List.mem_finRange _
  | some _ => change Bool at v; change v ∈ ([false,true] : List Bool); cases v <;> decide

def menu (s : State n) (a : Player m) := (actions n a).map (list x s a)

theorem menu_iff (s : State n) (a : Player m) (ys : List (State n)) :
    ys ∈ menu x s a ↔ ∃ v, list x s a v = ys := by
  simp only [menu,List.mem_map,all_actions,true_and]

end ATL.Complexity.ATSClauses
