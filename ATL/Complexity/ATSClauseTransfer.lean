import ATL.Complexity.ATSClauseRows

/-! MC-011. The numbered ATS preserves every one-step query
through the two finite bijections. The selected variable mask
then recovers the three-literal source question. -/
namespace ATL.Complexity.ATSClauses
open Encoding
variable {m n : Nat} (x : Instance m n)

def mask (m : Nat) : Vector Bool (players m).length :=
  Vector.ofFn fun a => (name a).isSome

theorem mask_eq (m : Nat) : InputFormula.members (mask m) = fun a => coalition (name a) := by
  funext a
  apply propext
  simp only [InputFormula.members,mask,Vector.getElem_ofFn,Fin.eta]
  cases name a <;> simp [coalition]

def numbered : Listed.Source where
  players := ⟨(players m).length,by rw [players_length]; omega⟩
  atoms := ⟨1,by decide⟩
  states := ⟨(states n).length,by rw [states_length]; omega⟩
  start := encode none
  rows := row x
  formula := .next (mask m) (.atom 0)

theorem legal : (numbered x).Valid := valid x

def M : Model (A m) (S n) (Fin 1) := ((numbered x).system (legal x)).toModel

theorem transfer (s : S n) (C : Player m → Prop) (U : State n → Prop) :
    (M x).cpre (fun a => C (name a)) (fun t => U (decode t)) s ↔
      (system x).toModel.cpre C U (decode s) := by
  classical
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨j,e⟩ := (M x).exists_completion _ s p
    refine ⟨fun a _ => expand x s j a,?_⟩
    intro w f
    let l : (row x s).Profile := fun a =>
      if C (name a) then j a else Classical.choose (local_surjective x s a (w (name a)))
    have eq : expand x s l = w := by
      funext a
      have g (i : A m) : expand x s l (name i) = w (name i) := by
        rw [expand_name]
        by_cases u : C (name i)
        · have e : l i = j i := if_pos u
          exact (congrArg (localMove x s i) e).trans
            ((expand_name x s j i).symm.trans (f _ u).symm)
        · have e : l i = Classical.choose (local_surjective x s i (w (name i))) := if_neg u
          exact (congrArg (localMove x s i) e).trans
            (Classical.choose_spec (local_surjective x s i (w (name i))))
      have v := g (player a)
      rw [name_player] at v
      exact v
    have ok := h l (fun a ha => (if_pos ha).trans (e a ha))
    change U (decode ((row x s).target s l)) at ok
    rw [target x s l,eq,decode_encode] at ok
    exact ok
  · rintro ⟨p,h⟩
    refine ⟨fun a ha => Classical.choose (local_surjective x s a (p (name a) ha)),?_⟩
    intro j e
    change U (decode ((row x s).target s j))
    rw [target x s j,decode_encode]
    apply h
    intro a ha
    have f (i : A m) (hi : C (name i)) : expand x s j (name i) = p (name i) hi := by
      rw [expand_name x s j i]
      exact (congrArg (localMove x s i) (e i hi)).trans
        (Classical.choose_spec (local_surjective x s i (p (name i) hi)))
    have v := f (player a)
    rw [name_player] at v
    exact v ha

theorem numbered_next :
    (M x).Satisfies (numbered x).formula.decode (numbered x).start ↔ Satisfiable x := by
  change (M x).Satisfies (.next (InputFormula.members (mask m)) (.atom 0)) (encode none) ↔ _
  have l : (M x).Satisfies (.atom 0) = fun s => marked x (decode s) :=
    funext fun s => propext (label_iff x (decode s))
  rw [mask_eq,Model.satisfies_next_iff_cpre,l,transfer,decode_encode]
  exact predecessor x

theorem compiled :
    (numbered x).compile.map modelCheck = some true ↔ Satisfiable x :=
  ((numbered x).check_compiled (legal x)).trans (numbered_next x)

end ATL.Complexity.ATSClauses
