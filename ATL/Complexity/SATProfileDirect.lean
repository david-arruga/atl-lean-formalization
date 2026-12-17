import ATL.Complexity.SATProfileCover

/-! Universal successor search can range over all signed profiles.
This equivalence is about the universal test. Individual legal and
direct decodings of the same digits need not agree. -/
namespace ATL.Complexity.SATProfileDirect
open TypeElimination.Voting SATProfileCover

variable {n m : Nat}

def vote (hm : 0 < m) (d : Fin (m+m+1)) : Sum (Fin m) (Fin m) :=
  if h : d.val < m then .inl ⟨_,h⟩
  else if t : d.val < m+m then .inr ⟨d.val-m,by omega⟩ else .inr ⟨0,hm⟩

def direct (hm : 0 < m) (d : Digits n m) : Profile n m := fun a => vote hm (d a)

def pack : Sum (Fin m) (Fin m) → Fin (m+m+1)
  | .inl i => ⟨i.val,by omega⟩
  | .inr i => ⟨m+i.val,by omega⟩

def encode (v : Profile n m) : Digits n m := fun a => pack (v a)

theorem onto (hm : 0 < m) (v : Profile n m) : direct hm (encode v) = v := by
  funext a
  change vote hm (pack (v a)) = v a
  cases v a with
  | inl i => simp [vote,pack,i.isLt]
  | inr i => simp [vote,pack,i.isLt]

variable (x : Encoding.FormulaInput) (p : SATSlotRule.Row x) (rs : List (SATSlotRule.Row x))
local notation "M" => List.length (slots x.tree)

theorem weaken (u : SATSlotRule.Row x) (v z : RootProfile x.tree)
    (h : Covers (ownerOf x.tree) v z) (ok : Matches x.tree p u z) : Matches x.tree p u v := by
  constructor
  · intro j mem vote
    exact ok.positive j mem (fun a ha => h.1 a j (vote a ha))
  · intro j mem neg
    exact ok.negative j mem (h.2 j neg)

theorem all_signed (hm : 0 < M) :
    survivesNext x.tree p rs = true ↔
      ∀ v : RootProfile x.tree, (chooseSuccessor x.tree p v rs).isSome = true := by
  rw [survivesNext_iff]
  constructor
  · intro h v
    obtain ⟨d,cover⟩ := legal (ownerOf x.tree) v hm
    have e := h d
    rw [selectChild,dif_pos hm,chooseSuccessor,List.isSome_find?,List.any_eq_true] at e
    obtain ⟨u,mem,matchU⟩ := e
    rw [chooseSuccessor,List.isSome_find?,List.any_eq_true]
    exact ⟨u,mem,decide_eq_true (weaken x p u v _ cover (of_decide_eq_true matchU))⟩
  · intro h d
    rw [selectChild,dif_pos hm]
    exact h _

theorem all_digits (hm : 0 < M) :
    survivesNext x.tree p rs = true ↔
      ∀ d : RootDigits x.tree, (chooseSuccessor x.tree p (direct hm d) rs).isSome = true := by
  rw [all_signed x p rs hm]
  exact ⟨fun h d => h _,fun h v => by simpa only [onto] using h (encode v)⟩

end ATL.Complexity.SATProfileDirect
