import ATL.Complexity.ATSCheckedFields

/-! A total proposal reader on arbitrary words, for a computed
positive state count. A failed parse carries no suffix guarantee. -/
namespace ATL.Complexity.ATSPromise.Checked
open Encoding Listed ATSRetained.Family

def offset (q n : Nat) (w : Word) := w.drop (n * indexWidth q)

theorem destinations (q : Nat) : Boundary (Field.dest q) (offset q) := by
  intro xs r
  change (Proposal.block xs ++ r).drop (xs.length * indexWidth q) = r
  rw [← Proposal.length,List.drop_left]

def afterProposal (q : Nat) (w : Word) := offset q (Count.amount w) (Count.rest w)

theorem proposalSuffix {q : Nat} (xs : List (Fin q)) (r : Word) :
    afterProposal q ((Field.dest q).list.bits xs ++ r) = r := by
  rw [Skip.form]
  obtain ⟨a,b⟩ := Count.fields (readHeader_putHeader xs.length (xs.flatMap (Field.dest q).bits ++ r))
  rw [afterProposal,a,b]
  exact destinations q xs r

theorem proposalIff (q : Nat) (w : Word) :
    (((Field.dest q).list.run w).1).isSome = true ↔
      (readHeader w).isSome = true ∧ ∀ i : Fin (Count.amount w),
        (Destination.result q (offset q i.val (Count.rest w))).isSome = true := by
  rw [success,list,every _ (destinations q)]
  simp only [Destination.result,success]

variable {X : Type} {C : Context X} {q : X → Nat} {w : X → Word}

theorem checkedProposal (a : Num C q) (pos : ∀ x, 0 < q x) (h : Emit C w) :
    Bit C (fun x => (((Field.dest (q x)).list.run (w x)).1).isSome) ∧
    Emit C (fun x => afterProposal (q x) (w x)) := by
  obtain ⟨b,_,n,t⟩ := Count.read h
  have z := Address.width a pos
  constructor
  · apply Test.toBit
    simp only [proposalIff]
    apply (Test.bit b).both
    apply Test.all n (f:=fun x i =>
      (Destination.result (q x) (offset (q x) i.val (Count.rest (w x)))).isSome = true)
    have v : Emit (extend n) (fun u => offset (q u.1) u.2.val (Count.rest (w u.1))) :=
      suffix (product (index n) (lift n z)) (lift n t) (fun _ => false) true
    exact Test.bit (Destination.read (lift n a) (fun u => pos u.1) v).1
  · exact suffix (product n z) t (fun _ => false) true

end ATL.Complexity.ATSPromise.Checked
