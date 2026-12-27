import ATL.Complexity.ATSPromiseHeader

/-! Compare a proposed fixed-width address with a prefix. Equal
length is established for the two fields, not for the remaining word. -/
namespace ATL.Complexity.ATSPromise.Compare
open Encoding ATSStack ATSRetained.Family

def table : Program Bool (Option Bool) Bool where
  start := false
  input _ := none
  answer q := if q then some true else none
  instruction _ c :=
    if (c (some false)).isSome then
      if c (some false) == c (some true) then
        (false,fun | none => .stay | some _ => .pop)
      else (true,fun | none => .push false | some _ => .stay)
    else (true,fun | none => .push true | some _ => .stay)

def pos (q : Bool) (x y r : Word) : State Bool (Option Bool) Bool :=
  ⟨q,fun | none => r | some false => x | some true => y⟩

theorem path (x y w : Word) (e : x.length = y.length) :
    ∃ z, table.Path (pos false x (y ++ w) []) (x.length+1) z ∧
      table.answer z.control = some true ∧ z.stacks none = [x == y] := by
  induction x generalizing y with
  | nil =>
    have : y = [] := List.eq_nil_of_length_eq_zero e.symm
    subst y
    exact ⟨_,.step rfl,rfl,rfl⟩
  | cons a x ih =>
    cases y with
    | nil => simp at e
    | cons b y =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at e
      by_cases h : a = b
      · subst b
        have step : table.Path (pos false (a::x) ((a::y) ++ w) []) 1
            (pos false x (y ++ w) []) := by
          apply Program.Path.step
          cases a <;> exact congrArg (State.mk false) (by
            funext i; rcases i with _ | (_ | _) <;> rfl)
        obtain ⟨z,t,g,r⟩ := ih y e
        refine ⟨z,(step.trans t).mono (by rw [List.length_cons]; omega),g,?_⟩
        rw [r]
        simp
      · have step : table.Path (pos false (a::x) ((b::y) ++ w) []) 1
            (pos true (a::x) ((b::y) ++ w) [false]) := by
          apply Program.Path.step
          cases a <;> cases b <;> try contradiction
          all_goals exact congrArg (State.mk true) (by funext i; rcases i with _ | (_ | _) <;> rfl)
        refine ⟨_,step.mono (by omega),rfl,?_⟩
        have u : (a::x == b::y) = false := by simp [h]
        rw [u]
        rfl

def link : Option Bool → Option (Unit ⊕ Unit)
  | none => none
  | some i => ATSRetained.joinWire i

theorem prefixBit {X : Type} {C : Context X} {u v w : X → Word}
    (a : Emit C u) (b : Emit C (fun x => v x ++ w x)) (e : ∀ x, (u x).length = (v x).length) :
    Bit C (fun x => u x == v x) := by
  apply (a.pair b).pass table link none 1 1
  intro x l fit
  have eq : table.enter link (Sum.elim (fun _ : Unit => u x) (fun _ : Unit => v x ++ w x)) =
      pos false (u x) (v x ++ w x) [] := by
    unfold Program.enter pos
    congr 1
    funext i
    rcases i with _ | (_ | _) <;> rfl
  obtain ⟨z,h,t,r⟩ := path _ _ (w x) (e x)
  dsimp only
  rw [eq,Nat.one_mul,Nat.pow_one]
  exact ⟨z,h.mono (Nat.succ_le_succ (fit (.inl ()))),t,r⟩

end ATL.Complexity.ATSPromise.Compare
