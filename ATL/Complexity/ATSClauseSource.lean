import ATL.Complexity.ATSClausePack

/-! MC-011 source semantics. A value is shared by all occurrences of
one name, independently of sign. The language is defined by the
mathematical encoding, with no reference to the timed reader. -/
namespace ATL.Complexity.ATSClauses.Binary
open Encoding

def Sat (f : Form) :=
  ∃ v : Word → Bool, ∀ c ∈ f, ∃ i, v (c i).1 = (c i).2

def Yes (w : Word) := ∃ f, w = printForm f ∧ Sat f

theorem sat_nil : Sat [] := ⟨fun _ => false,by simp⟩

theorem yes_iff (w : Word) : Yes w ↔ ∃ f, (parse w).out = some f ∧ Sat f := by
  simp only [Yes,parse_iff]

theorem yes_print (f : Form) : Yes (printForm f) ↔ Sat f := by
  constructor
  · rintro ⟨g,e,h⟩
    exact (print_injective e).symm ▸ h
  · exact fun h => ⟨f,rfl,h⟩

theorem name_mem (f : Form) (c : Triple) (h : c ∈ f) (i : Fin 3) : (c i).1 ∈ names f := by
  induction f with
  | nil => contradiction
  | cons a f ih =>
    rcases List.mem_cons.mp h with rfl | e
    · have p : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases p with rfl | rfl | rfl <;> simp [names]
    · exact .tail _ (.tail _ (.tail _ (ih e)))

theorem pack_sat (f : Form) (hf : 0 < f.length) :
    Satisfiable (pack f hf).out ↔ Sat f := by
  constructor
  · rintro ⟨v,h⟩
    refine ⟨fun a => v (position (names f) (names_positive f hf) a),?_⟩
    intro c e
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp e
    obtain ⟨i,u⟩ := h j
    rw [values,pack_get] at u
    exact ⟨i,u⟩
  · rintro ⟨v,h⟩
    refine ⟨fun a => v ((names f).get a),fun j => ?_⟩
    have e := List.get_mem f j
    obtain ⟨i,u⟩ := h _ e
    refine ⟨i,?_⟩
    rw [values,pack_get]
    simp only [rename,recover _ _ _ (name_mem f _ e i)]
    exact u

variable {m n : Nat} (x : Instance m n)

def spell (j : Fin n) : Triple := fun i =>
  (code (x.clause j i).1,(x.clause j i).2)

def printed := (List.finRange n).map (spell x)

theorem printed_length : (printed x).length = n := by simp [printed]

theorem printed_sat : Sat (printed x) ↔ Satisfiable x := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨fun a => v (code a),fun j =>
      h _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)⟩
  · rintro ⟨v,h⟩
    refine ⟨fun w => match readIndex m w with
      | some (a,_) => v a
      | none => false,?_⟩
    intro c e
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
    obtain ⟨i,u⟩ := h j
    exact ⟨i,by simp only [spell,code,readIndex_putIndex]; exact u⟩

theorem printed_names : names (printed x) = (ids x).map code := by
  unfold printed ids
  induction List.finRange n with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,names,ih,List.flatMap_cons,List.map_append,List.map_map]
    rfl

theorem printed_bits : (printForm (printed x)).length = n*(6*indexWidth m+7)+1 := by
  have eq (l : List (Fin m)) : cells (l.map code) = l.length*(indexWidth m+1) := by
    induction l with
    | nil => simp [cells]
    | cons i l ih =>
      rw [List.map_cons,cells,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      rw [code,putIndex_length,List.length_nil,Nat.add_zero]
  rw [printed_size,printed_length,printed_names,eq,ids_length,Nat.mul_add n,Nat.mul_add,
    Nat.mul_assoc,Nat.mul_left_comm n 6]
  omega

end ATL.Complexity.ATSClauses.Binary
