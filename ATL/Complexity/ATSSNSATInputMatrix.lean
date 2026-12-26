import ATL.Complexity.ATSSNSATInputArray

/-! Indexed levels, clauses and literals. Parsing checks tag-specific
index ranges. The validation pass then rejects each current or future
reference, even when it occurs in an otherwise satisfied clause. -/
namespace ATL.Complexity.ATSSNSAT.Input
open Encoding Guarded
variable {m n p : Nat}

abbrev Matrix (m n p : Nat) := Fin p → Fin n → Fin 3 → Literal m p

def matrix (m n p : Nat) : Reader (Matrix m n p) :=
  (((literal m p).directory 3).directory n).directory p

def permitted (r : Fin p) : Var m p → Bool
  | .inl _ => true
  | .inr u => decide (u.val < r.val)

theorem permitted_iff (r : Fin p) (a : Var m p) :
    permitted r a = true ↔ ∀ u, a = .inr u → u.val < r.val := by
  cases a <;> simp [permitted]

/-- At each level reserve eight operations for setup and iterator
management. Each clause receives 64 for the three indexed reads,
range generation, dispatch, tagged comparisons and conjunction.
This covers even a complete pass without short circuiting. -/
def validate (a : Matrix m n p) : Bill Bool :=
  ⟨(List.finRange p).all fun r =>
    (List.finRange n).all fun j =>
      (List.finRange 3).all fun i => permitted r (a r j i).1,
    p*(64*n+8)+8⟩

theorem validate_iff (a : Matrix m n p) :
    (validate a).out = true ↔ ∀ r j i u, (a r j i).1 = .inr u → u.val < r.val := by
  simp [validate,permitted_iff]

def payload (d : Data) := (matrix d.m d.n d.p).bits d.game.clause

def complete (m n p : Nat) (w : Word) : Bill (Option Data) :=
  if hn : 0 < n then
    if hp : 0 < p then
      let v := (matrix m n p).run w
      match v.out with
      | some (a,[]) =>
        let t := validate a
        let z := if h : t.out = true then
          some (Data.mk m n p ⟨a,(validate_iff a).mp h,hn⟩ hp) else none
        ⟨z,v.cost+t.cost+12⟩
      | _ => ⟨none,v.cost+8⟩
    else ⟨none,4⟩
  else ⟨none,2⟩

theorem complete_read (d : Data) :
    (complete d.m d.n d.p (payload d)).out = some d := by
  have v : ((matrix d.m d.n d.p).run (payload d)).out = some (d.game.clause,[]) :=
    ((matrix d.m d.n d.p).exactRead ..).mpr (List.append_nil _).symm
  have ok := (validate_iff _).mpr d.game.earlier
  simp only [complete,dif_pos d.game.positive,dif_pos d.positive,v,dif_pos ok]

theorem complete_sound {w : Word} {d : Data} (h : (complete m n p w).out = some d) :
    m = d.m ∧ n = d.n ∧ p = d.p ∧ w = payload d := by
  simp only [complete] at h
  split at h
  · split at h
    · split at h
      · rename_i a e
        split at h
        · cases h
          refine ⟨rfl,rfl,rfl,?_⟩
          exact (((matrix m n p).exactRead ..).mp e).trans (List.append_nil _)
        · contradiction
      · contradiction
    · contradiction
  · contradiction

end ATL.Complexity.ATSSNSAT.Input
