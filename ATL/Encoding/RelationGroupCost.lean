import ATL.Encoding.RelationGroupGame

/-! Scale by the size of the actual row. In particular a separate
full game budget is not needed for each quadratic grouping pass. -/
namespace ATL.Encoding.Listed.Relation.VM.Rows
open Forward Group

variable {k p q : Nat}

theorem unary_le (xs : List (Fin q)) :
    (Numeral.unary xs).length ≤ q*xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    rw [List.length_cons,Nat.mul_succ]
    simp only [Numeral.unary,List.flatMap_cons,List.length_append,putHeader_length,
      List.length_nil] at ih ⊢
    omega

variable (r : GameRow k p q)

theorem sizes :
    k ≤ r.size ∧ entries r.menus ≤ r.size ∧ choices r.menus ≤ r.size := by
  refine ⟨Nat.le_trans (RowMachine.players _) (Layer.input_le r),?_,?_⟩
  · rw [GameRow.size]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (indexWidth_pos _)) (Nat.le_add_left ..)
  · rw [GameRow.size]
    apply Nat.le_trans _ (Nat.le_add_right ..)
    apply Nat.le_trans _ (Nat.le_add_left ..)
    exact GameBounds.sum_mono _ _ _ (fun _ => Nat.le_succ _)

def multiplier (N : Nat) := 3*N+1

theorem volume (N : Nat) (h : r.size ≤ N) (hq : q ≤ N) :
    Gather.weight (lines r) ≤ multiplier N * r.size := by
  obtain ⟨_,e,c⟩ := sizes r
  have a := Nat.le_trans (ActionBits.storage r.menus)
    (Nat.mul_le_mul e (Nat.le_trans c h))
  have b := unary_le (Numeral.targets r)
  rw [Numeral.targets,List.length_map,fullProfiles_length] at b
  have g := Nat.le_trans b (Nat.mul_le_mul hq e)
  have f := Generate.length r.menus
  rw [Generate.words] at f
  rw [Gather.weight,generated,Layer.size,paired,Numeral.targets,f,multiplier,Nat.add_mul,Nat.one_mul,
    Nat.mul_assoc 3,Nat.mul_comm N r.size]
  rw [Nat.mul_comm N r.size] at g
  omega

def rate (N : Nat) := 15*(2*(N*N)+(N+1))

theorem layers (N : Nat) (h : r.size ≤ N) :
    Layer.duration r.menus ≤ rate N * r.size := by
  obtain ⟨a,e,c⟩ := sizes r
  have u := Generate.written r.menus
  rw [Generate.words] at u
  have b := Nat.le_trans (ActionBits.storage r.menus)
    (Nat.mul_le_mul e (Nat.le_trans c h))
  rw [Nat.mul_comm r.size N] at b
  have w := Nat.le_trans u (Nat.mul_le_mul (Nat.le_trans a h) b)
  have t := Nat.le_trans (Cache.cells r.menus)
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_trans a h) 1) e)
  apply Nat.le_trans (Layer.layers _)
  rw [Generate.records,rate,Nat.mul_assoc 15,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc N]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ w) t)

def price (N : Nat) := (5*(multiplier N*N)+3)*(multiplier N+1)

theorem gather_le (m : Word) (hm : m.length = k) (N : Nat) (h : r.size ≤ N) (hq : q ≤ N) :
    Gather.time m (lines r) ≤ price N * (r.size+1) := by
  have a := volume r N h hq
  have g := Gather.bound m (lines r) (fun z hz => (width r z hz).trans hm.symm) _ a
  apply Nat.le_trans g
  rw [Gather.budget,price,Nat.mul_assoc]
  apply Nat.mul_le_mul
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _
  · rw [Nat.add_mul,Nat.mul_succ]
    omega

def factor (N : Nat) := 30 + 2*rate N + 4*multiplier N + 2*price N

theorem row_le (m : Word) (hm : m.length = k) (N : Nat) (h : r.size ≤ N) (hq : q ≤ N) :
    time m r ≤ factor N * (r.size+1) := by
  have a := volume r N h hq
  have b := layers r N h
  have c := gather_le r m hm N h hq
  have g := Layer.input_le r
  have f := (sizes r).1
  unfold Gather.weight at a
  rw [time,Cut.time,Copies.time,factor,Nat.add_mul,Nat.add_mul,Nat.add_mul,
    Nat.mul_assoc 2,Nat.mul_assoc 2,Nat.mul_assoc 4]
  simp only [Nat.mul_succ] at c ⊢
  omega

end ATL.Encoding.Listed.Relation.VM.Rows
