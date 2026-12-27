import ATL.Complexity.ImplicitInvoke

/-! Replay a hypothetical history. One ordinary verifier recognizes an exact copy of the pending query. -/
namespace ATL.Complexity.Implicit.Sequential
open Encoding ATSStack ATSPromise ATSRetained.Family

open ATSOracleTape ATSOracleTape.Adaptive ATSVerifier ATSDialogue

theorem equality : ∃ V : Language, InP V ∧ ∀ q z, V (ATSVerifier.Family.pair q z) ↔ q = z := by
  let tape := fun p : Word × Word => ATSVerifier.Family.pair p.1 p.2
  have t : Emit (rawWords tape) tape := input _ (some ())
  unfold tape ATSVerifier.Family.pair at t
  obtain ⟨n,d⟩ := Header.read t
  obtain ⟨q,z⟩ := ATSCell.separate n d
  obtain ⟨V,p,h⟩ := onWords tape (Guess.eqTest q z)
  exact ⟨V,p,fun q z => h (q,z)⟩

variable {m c : Nat} {M : Machine m c} {e : Nat} {V : Language}
  (dec : M.DecidesWithin V (fun n => (n+2)^e))
  (eq : ∀ q z, V (ATSVerifier.Family.pair q z) ↔ q = z)
include dec eq in
theorem testQuery (q z : Word) : check M e 1 q (prefixOf z) = true ↔ q = z := by
  by_cases a : z.length ≤ q.length+2
  · have t : Witness.parse 1 q (prefixOf z) = some z := by
      simpa only [prefixOf,List.append_nil] using Witness.complete 1 q z [] (by simpa)
    rw [Adaptive.check,t,accept_iff M e dec,eq]
  · have t : Witness.parse 1 q (prefixOf z) = none := by
      simp [Witness.parse,prefixOf,readHeader_putHeader,a]
    rw [Adaptive.check,t]
    exact iff_of_false Bool.false_ne_true (by rintro rfl; omega)

variable {n a : Nat} (T : Table n a) (d : Nat)

def question (w : Word) (v : Fin ((w.length+2)^(d+1)) → Bool)
    (r : Fin ((w.length+2)^(d+1))) :=
  Frame.follow T [] ((controller T (ATSOracleTape.clock d)).poll (cursor T (ATSOracleTape.clock d) w v r.val))

def response (O : Word → Bool) : Result → Bool
  | .done b => b
  | .test q => O q

theorem reply (O : Word → Bool) (w : Word) (v : Fin ((w.length+2)^(d+1)) → Bool)
    (r : Fin ((w.length+2)^(d+1))) :
    respond (controller T (ATSOracleTape.clock d)) O (replay (controller T (ATSOracleTape.clock d)) w v r.val) =
      response O (question T d w v r) := by
  change respond _ O (cursor T (ATSOracleTape.clock d) w v r.val) = _
  unfold question respond
  cases (controller T (ATSOracleTape.clock d)).poll (cursor T (ATSOracleTape.clock d) w v r.val) <;> rfl

theorem small (w : Word) (v : Fin ((w.length+2)^(d+1)) → Bool)
    (r : Fin ((w.length+2)^(d+1))) {q : Word} (h : question T d w v r = .test q) :
    q.length ≤ ATSOracleTape.clock d w.length := by
  unfold question at h
  cases g : (controller T (ATSOracleTape.clock d)).poll (cursor T (ATSOracleTape.clock d) w v r.val) with
  | halt b => rw [g] at h; contradiction
  | ask u f =>
    rw [g] at h
    cases h
    exact query_length T (ATSOracleTape.clock d) w v r.val g

end ATL.Complexity.Implicit.Sequential
