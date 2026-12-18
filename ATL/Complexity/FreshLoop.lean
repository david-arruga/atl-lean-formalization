import ATL.Complexity.FreshStep

/-! Scan up to the blank. Arity and full consumption are checked later
by the supplied SAT decider on the expanded instruction stream. -/
namespace ATL.Complexity.FreshLoop
open Encoding Block Instructions DecisionLink FreshBranch FreshCode FreshStep OpPositions FreshStream

abbrev machine := DecisionCycle.loop FreshToken.machine more

def Result (k : Nat) (p : Positive) (g w : Word) (limit : Nat) :=
  let a := front k p g
  ∃ t ≤ limit, ∃ ok l s,
    Call machine a.length (Machine.initialTape (a ++ w)) t ok l s ∧
    if ok then ∃ os : List (Op k p.val), w = bits os ∧
      l = (a ++ bits (os.map wide)).length ∧ s = Machine.initialTape (a ++ bits (os.map wide))
    else Bad k p.val w

theorem scan (k : Nat) (p : Positive) (b fuel : Nat) (g w : Word)
    (room : (front k p g ++ w).length + w.length ≤ b) (enough : w.length < fuel) :
    Result k p g w (fuel * step b) := by
  induction fuel generalizing g w with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.succ_mul]
    obtain ⟨t,le,l,s,c,post⟩ := FreshToken.spec k p g w
    simp only [List.append_nil,List.nil_append] at c post le
    cases e : read k p.val w with
    | none =>
      rw [e] at c
      have z := budget (Nat.le_trans (Nat.le_add_right ..) room)
      exact ⟨t,by omega,false,_,_,DecisionCycle.reject more c,broken e⟩
    | some pair =>
      obtain ⟨o,r⟩ := pair
      obtain ⟨rfl,_,_⟩ := post o r e
      obtain ⟨cap,lt,d,hd,x⟩ := advance k p g r o room
      let g' := g ++ put (wide o) []
      let v := front k p g'
      have y := test v r
      have cat (os : List (Op k p.val)) :
          front k p g ++ bits ((o :: os).map wide) = v ++ bits (os.map wide) := by
        change _ ++ put (wide o) _ = _
        rw [OpPositions.append]
        simp [v,g',front,OpPositions.bits]
      cases r with
      | nil =>
        refine ⟨_,?_,true,_,_,DecisionCycle.done x y,?_⟩
        · omega
        · exact ⟨[o],rfl,by rw [cat]; simp [OpPositions.bits],by rw [cat]; rfl⟩
      | cons a r =>
        obtain ⟨u,hu,ok,j,z,q,h⟩ := ih g' (a :: r) cap (by omega)
        refine ⟨_,?_,ok,j,z,DecisionCycle.again x y q,?_⟩
        · omega
        · cases ok
          · exact earlier o (List.cons_ne_nil _ _) h
          · obtain ⟨os,eq,ej,ez⟩ := h
            exact ⟨o :: os,by rw [eq]; rfl,by rw [cat]; exact ej,by rw [cat]; exact ez⟩

end ATL.Complexity.FreshLoop
