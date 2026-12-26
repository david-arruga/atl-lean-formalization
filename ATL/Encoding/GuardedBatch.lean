import ATL.Encoding.GuardedRow

/-! Materialize every output row once in state order. The per-row
operations below reuse the state labels and externally indexed menus.
The traversal charges for the state enumeration as well as output. -/
namespace ATL.Encoding.Guarded
variable {X : Type} {q : Nat}

def visit (f : Fin q → Bill X) : List (Fin q) → Bill (List X)
  | [] => ⟨[],1⟩
  | i :: is =>
    let t := f i
    let l := visit f is
    ⟨t.out :: l.out,t.cost + l.cost + 2⟩

def batch (f : Fin q → Bill X) : Bill (List X) :=
  let v := visit f (List.finRange q)
  ⟨v.out,v.cost + (2*q+1)⟩

def sum (f : Fin q → Nat) := ((List.finRange q).map f).sum

theorem visit_spec (f : Fin q → Bill X) (is : List (Fin q)) :
    (visit f is).out = is.map (fun i => (f i).out) ∧
    (visit f is).cost = (is.map fun i => (f i).cost).sum + 2*is.length + 1 := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    simp only [visit,List.map_cons,List.sum_cons,List.length_cons,ih.1,ih.2,true_and]
    omega

theorem batch_out (f : Fin q → Bill X) :
    (batch f).out = (List.finRange q).map fun i => (f i).out := (visit_spec ..).1

theorem batch_cost (f : Fin q → Bill X) :
    (batch f).cost = sum (fun i => (f i).cost) + 4*q + 2 := by
  simp only [batch,(visit_spec ..).2,List.length_finRange,sum]
  omega

theorem batch_get (f : Fin q → Bill X) (i : Fin q) :
    (batch f).out[i.val]? = some (f i).out := by
  rw [batch_out,List.getElem?_map,List.getElem?_eq_getElem (by simp)]
  simp

theorem sum_affine (f g : Fin q → Nat) (a b : Nat) (h : ∀ i, f i ≤ a * g i + b) :
    sum f ≤ a * sum g + b*q := by
  have aux (is : List (Fin q)) : (is.map f).sum ≤ a*(is.map g).sum + b*is.length := by
    induction is with
    | nil => simp
    | cons i l ih =>
      have := h i
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_succ]
      omega
  simpa only [sum,List.length_finRange] using aux (List.finRange q)

theorem sum_constant (f : Fin q → Nat) (b : Nat) (h : ∀ i, f i ≤ b) : sum f ≤ b*q := by
  simpa only [Nat.zero_mul,Nat.zero_add] using
    sum_affine f (fun _ => 0) 0 b (by simpa using h)

theorem local_le (f : Fin q → Nat) (i : Fin q) : f i ≤ sum f :=
  GameBounds.one_le_sum _ _ (List.mem_finRange i)

/-- Equality of the expanded rows gives the identity relation on
the entire carrier. In particular every state is related both ways. -/
def game {k p : Nat} (hk : 0 < k) (rows : Fin q → GameRow k p q) : FiniteCGS k q p where
  players_pos := hk
  label s a := (rows s).labels[a.val] = true
  moveCount s a := ((rows s).menus a).val
  moves_pos s a := ((rows s).menus a).property
  transition s := (rows s).next

theorem same {k p : Nat} (hk : 0 < k) {a b : Fin q → GameRow k p q} (h : ∀ i, a i = b i) :
    (game hk a).toModel.AlternatingBisimulation (game hk b).toModel Eq := by
  rw [funext h]
  constructor
  · intro s t e u; subst t; rfl
  · intro s t e C m; subst t; exact ⟨m,fun u y => ⟨u,y,rfl⟩⟩
  · intro s t e C m; subst t; exact ⟨m,fun u y => ⟨u,y,rfl⟩⟩

end ATL.Encoding.Guarded
