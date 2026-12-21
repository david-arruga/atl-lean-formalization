import ATL.Encoding.ListedCompiler

namespace ATL.Encoding.Listed.Signature

/-! Uniform lower bound for any self-contained representation.
There are fewer binary words of length below p than p-bit labels.
The decoder may know p and need not be computable or prefix free. -/

def layer : Nat → List Word
  | 0 => [[]]
  | n+1 => (layer n).map (false :: ·) ++ (layer n).map (true :: ·)

def shorter : Nat → List Word
  | 0 => []
  | n+1 => layer n ++ shorter n

theorem layer_mem (w : Word) (p : Nat) : w ∈ layer p ↔ w.length = p := by
  induction p generalizing w with
  | zero => simp [layer]
  | succ p ih =>
    cases w with
    | nil => simp [layer]
    | cons b w => cases b <;> simp [layer,ih]

theorem shorter_mem (w : Word) (p : Nat) : w ∈ shorter p ↔ w.length < p := by
  induction p with
  | zero => simp [shorter]
  | succ p ih => rw [shorter,List.mem_append,layer_mem,ih]; omega

theorem layer_size (p : Nat) : (layer p).length = 2^p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [layer,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]; omega

theorem shorter_size (p : Nat) : (shorter p).length + 1 = 2^p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [shorter,List.length_append,layer_size,Nat.pow_succ]; omega

theorem distinct (p : Nat) : (layer p).Nodup := by
  have cons (b : Bool) (xs : List Word) (h : xs.Nodup) : (xs.map (b :: ·)).Nodup := by
    induction xs with
    | nil => simp
    | cons w l ih =>
      rw [List.nodup_cons] at h
      simp [h.1,ih h.2]
  induction p with
  | zero => simp [layer]
  | succ p ih =>
    rw [layer,List.nodup_append]
    refine ⟨cons _ _ ih,cons _ _ ih,?_⟩
    simp

theorem missing (p : Nat) (decode : Word → Vector Bool p) :
    ∃ v : Vector Bool p, ∀ w, decode w = v → p ≤ w.length := by
  classical
  let ys := (shorter p).map (fun w => (decode w).toList)
  have miss : ∃ w ∈ layer p, w ∉ ys := by
    apply Classical.byContradiction
    intro h
    have sub : layer p ⊆ ys :=
      fun w hw => Classical.byContradiction fun hn => h ⟨w,hw,hn⟩
    have e := (distinct p).length_le_of_subset sub
    rw [layer_size,show ys.length = (shorter p).length from List.length_map _] at e
    have := shorter_size p
    omega
  obtain ⟨w,hw,hn⟩ := miss
  let v : Vector Bool p := ⟨w.toArray,by simpa using (layer_mem w p).mp hw⟩
  refine ⟨v,fun u e => Nat.le_of_not_gt fun lt => hn ?_⟩
  exact List.mem_map.mpr ⟨u,(shorter_mem u p).mpr lt,by simp [e,v]⟩

end ATL.Encoding.Listed.Signature
