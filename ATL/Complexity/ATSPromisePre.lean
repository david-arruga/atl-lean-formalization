import ATL.Complexity.ATSPromiseExtension
import ATL.Complexity.ATSPreEquivalence

/-! A physical criterion for the promised predecessor upper bound.
The verifier must work on *all* candidate certificates on valid
one-step instances. Its machine receives only the two binary words. -/
namespace ATL.Complexity.ATSPromise
open Encoding ATSOnWords ATSRetained ATSVerifier.Family

structure Query where
  word : Word
  proof : Promised word
  guess : Word

def inputs := pairs Query.word Query.guess
def check (q : Query) := (ATSPreWord.certificate q.word q.guess).out

theorem question : Family.Emit inputs Query.word := Family.input inputs (some false)
theorem certificate : Family.Emit inputs Query.guess := Family.input inputs (some true)

theorem upper {b : Query → Bool} (h : Family.Bit inputs b)
    (sound : ∀ q, b q = true → Pre q.word)
    (complete : ∀ w (p : Promised w), Pre w →
      ∃ z : Word, z.length ≤ w.length ∧ b ⟨w,p,z⟩ = true) :
    ∃ K : Language, InNP K ∧ (∀ w, Promised w → (K w ↔ Pre w)) ∧
      ∀ L, InNP L → HardWriter.Reduces L K := by
  obtain ⟨V,poly,agree⟩ := extension Query.word Query.guess h
  have eq (w : Word) (p : Promised w) : Bounded.projection V 1 w ↔ Pre w := by
    constructor
    · rintro ⟨z,_,e⟩
      exact sound ⟨w,p,z⟩ ((agree ⟨w,p,z⟩).mp e)
    · intro e
      obtain ⟨z,l,yes⟩ := complete w p e
      exact ⟨z,by rw [Nat.pow_one]; omega,(agree ⟨w,p,z⟩).mpr yes⟩
  exact ⟨_,⟨V,1,poly,fun _ => Iff.rfl⟩,eq,fun _ => predecessorHard eq⟩

theorem accepts (q : Query) (e : check q = true) : Pre q.word := by
  obtain ⟨w,⟨x,d,ok,c,a,f⟩,z⟩ := q
  exact ⟨x,d,ok,c,a,f,by
    simp only [check,ATSPreWord.certificate,ATSDecode.parse_out,d,ATSPreWord.test,f] at e
    have t := Listed.Certificate.short _ _ _ _ e
    exact (Listed.Certificate.binary x ok x.start (fun i => c[i.val])
      (fun i => (x.rows i).labels[a.val])).mpr
        ⟨z,Nat.le_trans t ((x.rows x.start).choices_le (ok x.start)),e⟩⟩

theorem checked (h : Family.Bit inputs check) :
    ∃ K : Language, InNP K ∧ (∀ w, Promised w → (K w ↔ Pre w)) ∧
      ∀ L, InNP L → HardWriter.Reduces L K :=
  upper h accepts (fun _ p => (ATSPreWord.certificate_iff p).mp)

end ATL.Complexity.ATSPromise
