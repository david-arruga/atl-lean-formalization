import ATL.Complexity.ATSReplayRawPower

/-! Unary header and payload extraction. An absent delimiter or a
truncated payload is rejected before the power routine starts. -/
namespace ATL.Complexity.ATSOracleTape.Raw
open Encoding ATSStack
variable (d : Nat)

def header (n : Nat) (u : Word) : Frame d :=
  atPhase (Fin.last d) .header {cert := u, base := n+1, count := n, left := 1}

def takeWord (b k : Nat) (u v : Word) : Frame d :=
  atPhase (Fin.last d) .take {cert := u, tmp := v, base := b, count := k, left := 1}

def flipWord (b : Nat) (u v w : Word) : Frame d :=
  atPhase (Fin.last d) .flip {cert := u, tmp := v, word := w, base := b, left := 1}

theorem boot (u : Word) :
    (program d).tick ((program d).initial u) = header d 0 u := by
  apply same
  · rfl
  · intro i; cases i <;> try rfl
    change u.map id = u
    exact List.map_id u

theorem header_path (m n : Nat) (u : Word) :
    (program d).Path (header d m (putHeader n u)) (n+1)
      (takeWord d (m+n+2) (m+n) u []) := by
  induction n generalizing m with
  | zero => apply Program.Path.step; apply same; rfl; intro i; cases i <;> rfl
  | succ n ih =>
    rw [show m+(n+1)=m+1+n by omega]
    refine ((Program.Path.step ?_).trans (ih (m+1))).mono (by omega)
    apply same; rfl; intro i; cases i <;> rfl

theorem header_none (u : Word) (m : Nat) (e : readHeader u = none) :
    Done (header d m u) (u.length+1) none := by
  induction u generalizing m with
  | nil => exact reject (by simp) rfl
  | cons x u ih =>
    cases x with
    | false => contradiction
    | true =>
      simp only [readHeader,Option.map_eq_none_iff] at e
      apply (ih (m+1) e).step
      · apply same; rfl; intro i; cases i <;> rfl
      · simp only [List.length_cons]; omega

theorem take_path (b : Nat) (w u v : Word) :
    (program d).Path (takeWord d b w.length (w ++ u) v) (w.length+1)
      (flipWord d b u (w.reverse ++ v) []) := by
  induction w generalizing v with
  | nil => apply Program.Path.step; apply same; rfl; intro i; cases i <;> rfl
  | cons x w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ((Program.Path.step ?_).trans (ih (x::v))).mono (by simp [Nat.add_comm])
    apply same; rfl; intro i; cases i <;> rfl

theorem take_none (b k : Nat) (u v : Word) (e : u.length < k) :
    Done (takeWord d b k u v) (u.length+1) none := by
  induction u generalizing k v with
  | nil =>
    cases k with
    | zero => omega
    | succ => exact reject (by simp) rfl
  | cons x u ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [List.length_cons] at e
      apply (ih k (x::v) (by omega)).step
      · apply same; rfl; intro i; cases i <;> rfl
      · simp only [List.length_cons]; omega

theorem flip_path (b : Nat) (u v w : Word) :
    (program d).Path (flipWord d b u v w) (v.length+1)
      (meter (Fin.last d) (v.reverse ++ w) u .scale b 0 1 0 0) := by
  induction v generalizing w with
  | nil => apply Program.Path.step; apply same; rfl; intro i; cases i <;> rfl
  | cons x v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ((Program.Path.step ?_).trans (ih (x::w))).mono (by simp [Nat.add_comm])
    apply same; rfl; intro i; cases i <;> rfl

theorem payload_done (n : Nat) (v : Word) :
    Done (takeWord d (n+2) n v []) (2*n+5+15*(n+2)^(d+1))
      ((slice n v).bind fun (w,u) => masks (d+1) w u) := by
  cases e : slice n v with
  | none =>
    have h : v.length < n := by
      apply Nat.lt_of_not_ge; intro h
      rw [slice,if_pos (by omega)] at e
      contradiction
    exact (take_none d (n+2) n v [] h).before (.refl _) (by omega)
  | some x =>
    obtain ⟨w,u⟩ := x
    obtain ⟨rfl,rfl⟩ := slice_ok e
    have a := take_path d (w.length+2) w u []
    rw [List.append_nil] at a
    have b := flip_path d (w.length+2) u w.reverse []
    rw [List.reverse_reverse,List.append_nil,List.length_reverse] at b
    exact (power_done d w u).before (a.trans b) (by omega)

end ATL.Complexity.ATSOracleTape.Raw
