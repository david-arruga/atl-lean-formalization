import ATL.Complexity.ATSWitnessPower
import ATL.Complexity.ATSVerifierFamilyProjection

/-! Transfer the requested number of witness bits. Prepend the
original query and its separator, then the saved length marks.
Padding is never transferred to the output track. -/
namespace ATL.Complexity.ATSOracleTape.Witness
open Encoding ATSStack ATSVerifier.Family
variable (k : Nat) (s : Data) (q : Word)

def take (u v : Word) (n : Nat) :=
  phase k .take s (extra u q.reverse q.length n v)

theorem take_path (w u v : Word) :
    (program k).Path (take k s q (w ++ u) v w.length) (w.length+1)
      (phase k .flip s (extra u q.reverse q.length 0 (w.reverse ++ v))) := by
  induction w generalizing v with
  | nil =>
    apply Program.Path.step
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ((Program.Path.step ?_).trans (ih (b::v))).mono (by simp [Nat.add_comm])
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl

theorem flip (u v w : Word) :
    (program k).Path (phase k .flip s (extra u q.reverse q.length 0 v w)) (v.length+1)
      (phase k .prepend s (extra u q.reverse q.length 0 [] (v.reverse ++ w))) := by
  induction v generalizing w with
  | nil =>
    apply Program.Path.step
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl
  | cons b v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ((Program.Path.step ?_).trans (ih (b::w))).mono (by simp [Nat.add_comm])
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl

theorem prepend (n : Nat) (u v w : Word) :
    (program k).Path (phase k .prepend s (extra u v n 0 [] w)) (v.length+1)
      (phase k .mark s (extra u [] n 0 [] (putHeader 0 (v.reverse ++ w)))) := by
  induction v generalizing w with
  | nil =>
    apply Program.Path.step
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl
  | cons b v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ((Program.Path.step ?_).trans (ih (b::w))).mono (by simp [Nat.add_comm])
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl

theorem mark (n m : Nat) (u v : Word) :
    (program k).Path (phase k .mark s (extra u [] n 0 [] (putHeader m v))) (n+1)
      (phase k .done s (extra u [] 0 0 [] (putHeader (m+n) v))) := by
  induction n generalizing m with
  | zero =>
    apply Program.Path.step
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl
  | succ n ih =>
    rw [show m+(n+1)=m+1+n by omega]
    refine ((Program.Path.step ?_).trans (ih (m+1))).mono (by omega)
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl

theorem pack (w u : Word) :
    (program k).Path (take k s q (w ++ u) [] w.length) (2*w.length+2*q.length+4)
      (phase k .done s (extra u [] 0 0 [] (pair q w))) := by
  have a := take_path k s q w u []
  rw [List.append_nil] at a
  have b := flip k s q u w.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  have c := prepend k s q.length u q.reverse w
  rw [List.reverse_reverse,List.length_reverse] at c
  have d := mark k s q.length 0 u (q ++ w)
  rw [Nat.zero_add] at d
  exact (((a.trans b).trans c).trans d).mono (by omega)

end ATL.Complexity.ATSOracleTape.Witness
