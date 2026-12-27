import ATL.Complexity.BlockReduction

namespace ATL.Block.Tests
open Encoding Complexity
def left : Vector Bool 3 := #v[true,false,false]
def right : Vector Bool 3 := #v[false,true,true]
def mixed : InputFormula 3 2 :=
  .until left (.always right (.neg (.atom 1)))
    (.next left (.disj (.atom 0) (.next right (.atom 1))))

example : FiniteSatisfiable (Input.out mixed).decode ↔ FiniteSatisfiable mixed.decode :=
  Input.correct mixed
example : (Input.out mixed).decode = translate mixed.decode := Input.exactTree mixed
example : BlockWriter.writer (encodeFormula ⟨3,2,mixed⟩) =
    encodeFormula ⟨3,1,Input.out mixed⟩ := BlockWriter.onTree mixed (by decide)
example : ¬Marker.Single.language 3 (BlockWriter.writer []) := by
  rw [BlockWriter.fixed_iff,FixedDecision.language,FixedReject.guard]
  rintro ⟨⟨v,e⟩,_⟩
  simp [putHeader] at e
example : ¬Marker.Single.language 2 (BlockWriter.writer (encodeFormula ⟨3,2,mixed⟩)) := by
  rw [BlockWriter.fixed_iff,FixedDecision.language,FixedReject.guard,FixedReject.header]
  exact fun h => (by decide : 3 ≠ 2) h.1
example (r : Nat) : HardWriter.Reduces (FixedDecision.language r)
    (Marker.Single.language r) := BlockWriter.reduction r
example {k q p : Nat} (M : FiniteCGS k q p) (s : Fin q) (a : Fin k) :
    Listed ((plans M.toModel.toGame (width p)).Action s a) :=
  finite_plans M _ s a

#guard width 2 == 7
#guard slot (0 : Fin 2) == 3
#guard slot (1 : Fin 2) == 5
#guard BlockWriter.field 3 (putTree mixed []) == left.toList
#guard BlockWriter.field 3 (putTree (InputFormula.always right (InputFormula.atom (0 : Fin 2))) []) == right.toList
#guard decodeFormula (encodeFormula ⟨3,1,Input.out mixed⟩) |>.isSome
#guard (decodeFormula (encodeFormula ⟨3,1,Input.out mixed⟩ ++ [false])).isNone

-- The current state selects which of two players controls the successor.
def split : Game (Fin 2) Bool where
  Action _ _ := Bool
  actionNonempty _ _ := ⟨false⟩
  next s j := if s then j 0 else j 1

def first : Fin 2 → Prop := fun a => a = 0

example : (plans split 2).cpre first (fun t => t = true) true := by
  rw [plans_pre]
  refine ⟨fun _ _ => true,fun j h => ?_⟩
  have e : split.next true j = true := h 0 rfl
  rw [e]
  exact ⟨fun _ _ => true,fun l g => g 0 rfl⟩

example : ¬(plans split 2).cpre first (fun t => t = true) false := by
  rw [plans_pre]
  rintro ⟨m,h⟩
  let j := fun a : Fin 2 => if a = 0 then m 0 rfl else false
  have v := h j (by intro a ha; change a = 0 at ha; subst a; simp [j])
  have e : split.next false j = false := rfl
  rw [e] at v
  obtain ⟨l,g⟩ := v
  exact Bool.false_ne_true (g (fun a => if a = 0 then l 0 rfl else false)
    (by intro a ha; change a = 0 at ha; subst a; simp))

end ATL.Block.Tests
