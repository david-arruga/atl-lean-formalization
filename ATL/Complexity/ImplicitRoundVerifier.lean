import ATL.Complexity.ImplicitRound

/-! An empty certificate detects a true halt. A pending question requires a checked copy and the supplied pair. -/
namespace ATL.Complexity.Implicit.Sequential
open Encoding ATSStack ATSPromise ATSRetained.Family

open ATSOracleTape ATSOracleTape.Adaptive ATSVerifier ATSDialogue

variable {n a : Nat} (T : Table n a) (d k : Nat)

theorem realizer {V : Language} (p : InP V) (s j : Nat) :
    ∃ B : Language, InP B ∧ ∀ u : Round d k,
      B u.tape ↔ choice V s j (question T d u.word u.answers u.index) u.x u.y := by
  obtain ⟨E,⟨e,m,c,M,dec⟩,eq⟩ := equality
  obtain ⟨h,x,y⟩ := Round.ports (d:=d) (k:=k)
  obtain ⟨q,g⟩ := payloadTest p s j x y
  have t := Adaptive.polynomial T d M e 1 dec
  have b := invoke t h
  have u := invoke t (append h (header q))
  obtain ⟨B,r,f⟩ := onWords _ (b.either (u.both g))
  refine ⟨B,r,fun z => (f z).trans ?_⟩
  have v : z.history ++ prefixOf (proposed z.x) =
      ATSSequential.input z.word z.answers z.index (prefixOf (proposed z.x)) := by
    simp [Round.history,ATSSequential.input]
  rw [v,Round.history]
  simp only [Adaptive.language,Adaptive.verify_input]
  unfold question
  cases (controller T (ATSOracleTape.clock d)).poll (cursor T (ATSOracleTape.clock d) z.word z.answers z.index.val) with
  | halt b => simp [Frame.follow,confirm,choice]; exact fun h _ => h
  | ask q f =>
    have no : Adaptive.check M e 1 q [] = false := by rfl
    simp only [Frame.follow,confirm,no,Bool.false_eq_true,false_or,testQuery dec eq,choice]

end ATL.Complexity.Implicit.Sequential
