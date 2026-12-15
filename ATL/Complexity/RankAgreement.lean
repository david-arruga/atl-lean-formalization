import ATL.Encoding.WordAddress

/-! Compare two table indices by scanning menus and coalition bits
backwards. No tuple of moves is needed by the comparison algorithm. -/
namespace ATL.Complexity.RankAgreement
open Encoding ProfileRank

variable {k : Nat}

theorem onto (d : Menus k) (n : Nat) (lt : n < entries d) : ∃ j, rank d j = n := by
  induction k generalizing n with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,by rw [entries] at lt; rw [rank]; omega⟩
  | succ k ih =>
    let m := entries (tailMenus d)
    have pos : 0 < m := entries_pos _
    have h : n / m < (d 0).val := by
      rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
      exact lt
    obtain ⟨j,e⟩ := ih (tailMenus d) (n % m) (Nat.mod_lt _ pos)
    refine ⟨joinMove (d := d) ⟨n/m,h⟩ j,?_⟩
    rw [rank]
    change n/m*m+rank (tailMenus d) j = _
    rw [e,Nat.mul_comm,Nat.div_add_mod]

def stream (d : Menus k) (c : Fin k → Bool) :=
  ((List.finRange k).map fun i => ((d i).val,c i)).reverse

theorem size (d : Menus k) (c : Fin k → Bool) : (stream d c).length = k := by
  simp [stream]

abbrev State := Nat × Nat × Bool

def tick (s : State) (field : Nat × Bool) : State :=
  let m := field.1
  (s.1/m,s.2.1/m,s.2.2 && (!field.2 || s.1%m == s.2.1%m))

theorem bounded (s : State) (f : Nat × Bool) :
    (tick s f).1 ≤ s.1 ∧ (tick s f).2.1 ≤ s.2.1 :=
  ⟨Nat.div_le_self ..,Nat.div_le_self ..⟩

theorem digit (m a b i j : Nat) (l : i < m) (r : j < m) (flag bit : Bool) :
    tick (a*m+i,b*m+j,flag) (m,bit) = (a,b,flag && (!bit || i == j)) := by
  have pos : 0 < m := by omega
  simp only [tick,Nat.mul_comm a m,Nat.mul_comm b m,Nat.mul_add_mod,Nat.mul_add_div pos,
    Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r,Nat.div_eq_of_lt l,Nat.div_eq_of_lt r,Nat.add_zero]

def agrees (d : Menus k) (c : Fin k → Bool) (i j : Nat) :=
  ((stream d c).foldl tick (i,j,true)).2.2

theorem peel (d : Menus k) (c : Fin k → Bool) (i j : Joint d) (a b : Nat) :
    ∃ z, (stream d c).foldl tick (accumulate d i a,accumulate d j b,true) = (a,b,z) ∧
      (z = true ↔ ∀ u, c u = true → i u = j u) := by
  induction k generalizing a b with
  | zero => exact ⟨true,rfl,iff_of_true rfl (fun u => Fin.elim0 u)⟩
  | succ k ih =>
    have e : stream d c = stream (tailMenus d) (fun u => c u.succ) ++ [((d 0).val,c 0)] := by
      simp [stream,List.finRange_succ,List.map_map,tailMenus,Function.comp_def]
    obtain ⟨z,h,t⟩ := ih (tailMenus d) (fun u => c u.succ) (rest i) (rest j)
      (a*(d 0).val+(i 0).val) (b*(d 0).val+(j 0).val)
    rw [e,List.foldl_append,accumulate,accumulate,h,List.foldl_cons,List.foldl_nil,
      digit _ _ _ _ _ (i 0).isLt (j 0).isLt]
    refine ⟨_,rfl,?_⟩
    rw [Fin.forall_fin_succ]
    cases c 0 <;> simp [t,rest,← Fin.ext_iff,and_comm] <;> first | exact Iff.rfl | exact fun _ => Iff.rfl

theorem correct (d : Menus k) (c : Fin k → Bool) (i j : Joint d) :
    agrees d c (rank d i) (rank d j) = true ↔ ∀ u, c u = true → i u = j u := by
  obtain ⟨z,h,e⟩ := peel d c i j 0 0
  rw [from_zero,from_zero] at h
  rw [agrees,h]
  exact e

end ATL.Complexity.RankAgreement
