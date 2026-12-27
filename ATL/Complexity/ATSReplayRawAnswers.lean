import ATL.Complexity.ATSReplayRawStack

/-! The second mask must be consumed to its end, including any
unneeded padding. The first count bits are saved and restored to
their original order. -/
namespace ATL.Complexity.ATSOracleTape.Raw
open Encoding ATSStack
variable {d : Nat}

theorem slice_zero (u : Word) : slice 0 u = some ([],u) := by simp [slice]

theorem slice_empty (p : Nat) : slice (p+1) [] = none := by simp [slice]

theorem slice_cons (p : Nat) (b : Bool) (u : Word) :
    slice (p+1) (b::u) = (slice p u).map fun (m,t) => (b::m,t) := by
  by_cases h : p ≤ u.length <;> simp [slice,h]

def scan (d : Nat) (ph : Phase) (w u : Word) (l r k : Nat)
    (tmp prior : Word := []) : Frame d :=
  atPhase 0 ph {word := w, cert := u, base := w.length+2, left := l, right := r, count := k,
                tmp := tmp, prior := prior, fuel := (w.length+2)^d}

theorem reverse_done (w u v t : Word) (k : Nat) :
    Done (scan d .reverse w u 0 0 k v t) (v.length+1) (some ⟨w,v.reverse ++ t,u⟩) := by
  induction v generalizing t with
  | nil =>
    refine ⟨scan d .accept w u 0 0 k [] t, .step ?_, ?_⟩
    · apply same; rfl; intro i; cases i <;> rfl
    · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons b v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply (ih (b::t)).step
    · apply same; rfl; intro i; cases i <;> rfl
    · simp [Nat.add_comm]

def chosen (w u : Word) (p k : Nat) (v : Word := []) : Option Packet :=
  (slice p u).map fun (a,z) => ⟨w,v.reverse ++ a.take k,z⟩

theorem answers_done (w u v : Word) (k p : Nat) :
    Done (scan d .answers w u p 0 k v []) (2*p+v.length+2) (chosen w u p k v) := by
  induction p generalizing u v k with
  | zero =>
    simp only [chosen,slice_zero,Option.map_some,List.take_nil]
    apply (reverse_done w u v [] k (d:=d)).step <;> try omega
    apply same; rfl; intro i; cases i <;> rfl
  | succ p ih =>
    cases u with
    | nil =>
      rw [chosen,slice_empty,Option.map_none]
      exact reject (by omega) rfl
    | cons b u =>
      cases k with
      | zero =>
        have e : chosen w (b::u) (p+1) 0 v = chosen w u p 0 v := by
          simp only [chosen,slice_cons,Option.map_map]
          cases slice p u <;> rfl
        rw [e]
        apply (ih u v 0).step
        · apply same; rfl; intro i; cases i <;> rfl
        · omega
      | succ k =>
        have e : chosen w (b::u) (p+1) (k+1) v = chosen w u p k (b::v) := by
          simp only [chosen,slice_cons,Option.map_map]
          cases slice p u with
          | none => rfl
          | some x => simp [List.reverse_cons,List.append_assoc]
        rw [e]
        apply (ih u (b::v) k).step
        · apply same; rfl; intro i; cases i <;> rfl
        · simp only [List.length_cons]; omega

end ATL.Complexity.ATSOracleTape.Raw
