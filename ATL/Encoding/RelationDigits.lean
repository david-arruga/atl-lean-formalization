import ATL.Encoding.RelationTrace

namespace ATL.Encoding.Listed.Relation.Reader
open Wire.Pull.Header Wire.Pull.Arithmetic

variable (e : Env) (w : Word) (o : Logs)

theorem unwind (n q : Nat) (d : Word) (z : Nat) :
    Trace (z+1) (atPC (.unwind e n q d z) w o)
      (atPC (.build e n q (List.replicate z false ++ d)) w o) := by
  induction z generalizing d with
  | zero => exact Trace.one rfl
  | succ z ih =>
    rw [List.replicate_succ' (n := z),List.append_assoc]
    exact Trace.next rfl (ih (false::d))

theorem carry (n q : Nat) (d : Word) (z : Nat) :
    Trace (2*(inc d).2+z) (atPC (.carry e n q d z) w o)
      (atPC (.build e n q (List.replicate z false ++ (inc d).1)) w o) := by
  induction d generalizing z with
  | nil =>
    apply Trace.more (Trace.next rfl (unwind e w o n q [true] z))
    simp [inc]; omega
  | cons b d ih =>
    cases b with
    | false =>
      apply Trace.more (Trace.next rfl (unwind e w o n q (true::d) z))
      simp [inc]; omega
    | true =>
      have g := ih (z+1)
      rw [List.replicate_succ' (n := z),List.append_assoc] at g
      apply Trace.more (Trace.next rfl g)
      simp [inc]; omega

theorem buildRun (n i : Nat) :
    Trace (n+2*((build (i+n)).visits-(build i).visits))
      (atPC (.build e n (i+1) (build i).digits) w o)
      (atPC (.build e 0 (i+n+1) (build (i+n)).digits) w o) := by
  induction n generalizing i with
  | zero => exact Trace.refl _ _
  | succ n ih =>
    rw [show i+n.succ = i.succ+n by omega]
    have h := carry e w o n (i+2) (build i).digits 0
    have le : (build (i+1)).visits ≤ (build (i+1+n)).visits := by
      generalize i+1 = j
      clear ih h
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        rw [← Nat.add_assoc,build]
        exact Nat.le_trans ih (Nat.le_add_right ..)
    apply Trace.more (Trace.next rfl (h.join (ih (i+1))))
    simp only [Nat.succ_eq_add_one,build,advance] at le ⊢
    omega

theorem turn (s : Loop) (d v : Word) :
    Trace (d.length+1) (atPC (.turn s d v) w o)
      (atPC (.index (.point s) (d.reverse ++ v) [] []) w o) := by
  induction d generalizing v with
  | nil => exact Trace.one rfl
  | cons b d ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact Trace.next rfl (ih (b::v))

def ceiling (q : Nat) := (limit q).reverse

theorem width_le (q : Nat) (hq : 0 < q) : indexWidth q ≤ q :=
  (indexWidth_le_iff ..).mpr ⟨hq,Nat.le_of_lt Nat.lt_two_pow_self⟩

@[simp] theorem ceiling_length (q : Nat) : (ceiling q).length = indexWidth q := by
  simp [ceiling,limit,prepare_size]

theorem prepareRun (n : Nat) :
    Trace (6*(n+1)+2) (atPC (.build e n 1 []) w o)
      (atPC (.index (.point ⟨e,n+1⟩) (ceiling (n+1)) [] []) w o) := by
  have a := buildRun e w o n 0
  rw [Nat.zero_add] at a
  have b := turn w o ⟨e,n+1⟩ (pad (build n).digits) []
  rw [List.append_nil] at b
  unfold ceiling
  rw [← limit_eq,Nat.add_sub_cancel]
  apply Trace.more (a.join (Trace.next rfl b))
  have := visits_exact n
  have := width_le (n+1) (by omega)
  rw [show pad (build n).digits = limit (n+1) from limit_eq (n+1),limit,prepare_size]
  omega

end ATL.Encoding.Listed.Relation.Reader
