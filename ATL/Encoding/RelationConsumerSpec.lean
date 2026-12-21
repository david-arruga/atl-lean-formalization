import ATL.Encoding.RelationConsumer

namespace ATL.Encoding.Listed.Relation.Validation.Consumer
open Forward.Physical Wire.Pull.Project

/-- Functional observation of a terminal tape. This is outside the
machine bound. The head gives the number of positive data cells. -/
def extract (t : Tape) : Word :=
  List.ofFn fun i : Fin t.head.toNat => (t.cells ((i.val : Int)+1)).getD false

theorem extract_eq (w : Word) : extract (place w.reverse) = w := by
  apply List.ext_getElem
  · simp [extract,place]
  intro i hi hj
  simp only [extract,List.getElem_ofFn,place,Model.outputCell,List.getElem?_eq_getElem hj]
  rfl

def observe {K : Nat} (s : State K) (back : Bool) : Option Bool :=
  match s with
  | .pass l r m => solveWords (extract l) (extract r) (extract m) back
  | _ => none

theorem agree (K : Nat) (w : Word) (back : Bool) :
    observe (finish K w) back = (limited K w back).1 := by
  unfold finish
  cases h : permitted K w with
  | none => exact ((noAnswer K w back).mp h).symm
  | some z =>
    obtain ⟨rfl,hk,ok⟩ := (permitted_iff ..).mp h
    have cap : ∀ y, decode (pair.bits z) = some y → y.left.players.val ≤ K := by
      intro y a
      rw [(decoded _ z).mpr rfl] at a
      cases a
      exact hk
    simp only [success,observe,translated,extract_eq,correct z ok,limited_eq K _ back cap,erase_meter]

theorem interface (K : Nat) (w : Word) :
    ∃ t, t ≤ 2*K+61*w.length+17+768*w.length^(K+3) ∧
      stopped (run t (start K w)) ∧ (∀ j, j < t → stopped (run j (start K w)) = false) ∧
      ∀ back b, observe (run t (start K w)) back = some b ↔
        ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧
          ∃ ok : legal z, (b = true ↔ Related z back ok) := by
  obtain ⟨t,a,h,l⟩ := first K w
  rw [price_eq] at a
  refine ⟨t,a,by rw [h,done],l,?_⟩
  intro back b
  rw [h,agree,limited_iff]

end ATL.Encoding.Listed.Relation.Validation.Consumer
