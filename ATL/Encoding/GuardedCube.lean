import ATL.Encoding.GuardedMentions

/-! Orient every edge of the Boolean cube from a smaller weight to a
larger one. If adjacent vertices have different weights, each edge is
seen at exactly one endpoint. The argument includes dimension zero. -/
namespace ATL.Encoding.Guarded.Cube
variable {k : Nat}

def flip (a : Fin k) (u : Fin k → Bool) : Fin k → Bool :=
  fun b => if b = a then !(u b) else u b

theorem flip_flip (a : Fin k) (u : Fin k → Bool) : flip a (flip a u) = u := by
  funext b
  by_cases e : b = a <;> simp [flip,e]

def binary (k : Nat) : Menus k := fun _ => ⟨2,by decide⟩

def bits (j : Joint (binary k)) : Fin k → Bool := fun a => (j a).val == 1

def indices (u : Fin k → Bool) : Joint (binary k) := fun a =>
  if u a then ⟨1,by exact Nat.lt_succ_self 1⟩ else ⟨0,by exact Nat.zero_lt_succ 1⟩

theorem bits_indices (u : Fin k → Bool) : bits (indices u) = u := by
  funext a
  cases h : u a <;> simp [bits,indices,h]

theorem indices_bits (j : Joint (binary k)) : indices (bits j) = j := by
  funext a
  apply Fin.ext
  have b : (j a).val < 2 := (j a).isLt
  simp only [bits,indices,beq_iff_eq]
  split <;> dsimp only <;> omega

def vertices (k : Nat) := (fullProfiles (binary k)).map bits

theorem vertices_mem (u : Fin k → Bool) : u ∈ vertices k :=
  List.mem_map.mpr ⟨indices u,mem_fullProfiles _ _,bits_indices u⟩

theorem vertices_nodup (k : Nat) : (vertices k).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ (fullProfiles_nodup (binary k))
  intro i j h e
  exact h (by rw [← indices_bits i,← indices_bits j,e])

theorem vertices_length (k : Nat) : (vertices k).length = 2^k := by
  rw [vertices,List.length_map,fullProfiles_length]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [entries,Nat.pow_succ]
    exact congrArg (· * 2) ih

theorem flip_perm (a : Fin k) : ((vertices k).map (flip a)).Perm (vertices k) := by
  have h : ((vertices k).map (flip a)).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (vertices_nodup k)
    intro u v m e
    exact m (by rw [← flip_flip a u,← flip_flip a v,e])
  apply (List.perm_ext_iff_of_nodup h (vertices_nodup k)).mpr
  intro u
  exact ⟨fun _ => vertices_mem u,fun _ =>
    List.mem_map.mpr ⟨flip a u,vertices_mem _,flip_flip a u⟩⟩

theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem split_sum {X : Type} (xs : List X) (f g : X → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

def rising (w : (Fin k → Bool) → Nat) (u : Fin k → Bool) (a : Fin k) : Nat :=
  if w u < w (flip a u) then 1 else 0

variable (w : (Fin k → Bool) → Nat)
  (h : ∀ (u : Fin k → Bool), ∀ a : Fin k, w u ≠ w (flip a u))
include h

theorem one_end (u : Fin k → Bool) (a : Fin k) :
    rising w u a + rising w (flip a u) a = 1 := by
  have := h u a
  simp only [rising,flip_flip]
  split <;> split <;> omega

theorem lane (a : Fin k) :
    2 * ((vertices k).map fun u => rising w u a).sum = 2^k := by
  let f := fun u => rising w u a
  have e := sum_perm ((flip_perm a).map f)
  rw [List.map_map] at e
  have t := split_sum (vertices k) f (f ∘ flip a)
  rw [e] at t
  have b : (fun u => f u + (f ∘ flip a) u) = (fun _ => 1) :=
    funext fun u => one_end w h u a
  rw [b,List.map_const',List.sum_replicate_nat,vertices_length,Nat.mul_one] at t
  rw [Nat.two_mul]
  exact t.symm

theorem count_lanes (as : List (Fin k)) :
    2 * ((vertices k).map (fun u => (as.map (rising w u)).sum)).sum = as.length * 2^k := by
  induction as with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [split_sum,Nat.mul_add,lane w h a,ih,Nat.succ_mul,Nat.add_comm]

theorem count :
    ∃ xs : List (Fin k → Bool), xs.Nodup ∧ xs.length = 2^k ∧
      k * 2^k ≤ 2 * (xs.map (fun u => ((List.finRange k).map
        (fun a => if w u < w (flip a u) then 1 else 0)).sum)).sum := by
  have b := count_lanes w h (List.finRange k)
  rw [List.length_finRange] at b
  exact ⟨vertices k,vertices_nodup k,vertices_length k,Nat.le_of_eq b.symm⟩

end ATL.Encoding.Guarded.Cube
