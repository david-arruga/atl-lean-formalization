import ATL.Complexity.ATSAdaptiveDecider

/-! A single length for the new existential certificate covers all possible
questions on the current input. The history contains only old answers.
No earlier witness has to be supplied or checked. -/
namespace ATL.Complexity.ATSOracleTape.Adaptive
open Encoding ATSStack ATSDialogue ATSVerifier.Family
variable {n a m c : Nat} (T : Table n a) (d : Nat) (M : Machine m c) (e k : Nat)

def width (d k : Nat) := (d+2)*k+2

theorem sufficient (N i : Nat) (h : i ≤ clock d N) :
    2*(i+2)^k+1 ≤ (N+2)^width d k := by
  have g : i+2 ≤ (N+2)^(d+2) := by
    have := Nat.pow_pos (n:=d) (show 0 < N+2 by omega)
    have p := Nat.mul_le_mul_left ((N+2)^d) (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2)
    rw [Nat.pow_add]
    unfold clock at h
    omega
  have a := Nat.pow_le_pow_left g k
  have b := Nat.mul_le_mul_left (((N+2)^(d+2))^k)
    (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2)
  have f : 0 < (i+2)^k := Nat.pow_pos (by omega)
  rw [width,Nat.pow_add,Nat.pow_mul]
  omega

theorem verify_input (w : Word) (v : Fin ((w.length+2)^(d+1)) → Bool)
    (r : Fin ((w.length+2)^(d+1))) (z : Word) :
    verify T d M e k (ATSSequential.input w v r z) =
      confirm M e k z (Frame.follow T [] ((controller T (clock d)).poll
        (cursor T (clock d) w v r.val))) := by
  rw [verify,Raw.read_eq,decode_input]
  have h := Frame.follow_prefix T (clock d) w (ATSSequential.earlier v r) r.val
    (Nat.le_of_lt r.isLt) []
  have f : cursor T (clock d) w (ATSSequential.earlier v r) r.val =
      cursor T (clock d) w v r.val := by
    apply causal
    intro j lt
    exact if_pos lt
  rw [List.append_nil,f] at h
  simp only [Option.map_some,Raw.project,Raw.Packet.result]
  rw [Frame.drive_eq T _ _ _ _ (Frame.initial_models T w)]
  exact congrArg (confirm M e k z) h

variable (O : Word → Bool) {V : Language}
  (dec : M.DecidesWithin V (fun n => (n+2)^e))
  (oracle : ∀ q, O q = true ↔ Bounded.projection V k q)
include dec oracle

theorem checks :
    Checks (controller T (clock d)) O (language T d M e k) (d+1) (width d k) := by
  intro w v r
  simp only [language,verify_input]
  change respond _ O (cursor T (clock d) w v r.val) = true ↔ _
  unfold respond
  cases g : (controller T (clock d)).poll (cursor T (clock d) w v r.val) with
  | halt b =>
    simp only [Frame.follow,confirm]
    exact ⟨fun h => ⟨List.replicate _ false,List.length_replicate,h⟩,
      fun ⟨_,_,h⟩ => h⟩
  | ask q f =>
    have l := query_length T (clock d) w v r.val g
    exact (oracle q).trans (checked M e k dec q _ (sufficient d k _ _ l))

end ATL.Complexity.ATSOracleTape.Adaptive
