import ATL.Complexity.ImplicitActionArray

/-! Recover the remainder of an ordered list, each guard and each destination, including the fallback. -/
namespace ATL.Complexity.Implicit.Access
open Encoding Guarded ATSPromise ATSRetained.Family Implicit.Stream

variable {X : Type} {C : Context X} {k q : X → Nat} {w : X → Word}
  {a : (x : X) → Guarded.Program (k x) (q x)}

def endOf {k q : Nat} (a : Guarded.Program k q) (w : Word) :=
  putIndex a.fallback [] ++ w

def rulesOf {k q : Nat} (a : Guarded.Program k q) (w : Word) :=
  series a.rules ++ endOf a w

theorem unpack (d : Emit C (fun x => (Wire.program _ _).bits (a x) ++ w x)) :
    Num C (fun x => (a x).rules.length) ∧ Emit C (fun x => rulesOf (a x) (w x)) := by
  have e (x : X) : (Wire.program _ _).bits (a x) ++ w x =
      putHeader (a x).rules.length (rulesOf (a x) (w x)) := by
    change ((rule _ _).list.bits (a x).rules ++ putIndex (a x).fallback []) ++ w x = _
    rw [List.append_assoc,Skip.form]
    rfl
  simp only [e] at d
  exact Header.read d

theorem skipRules {n : X → Nat} (b : Num C k) (c : Num C q)
    (hk : ∀ x, 0 < k x) (hq : ∀ x, 0 < q x)
    (d : Emit C w) (g : Num C n) :
    Emit C (fun x => pastRules (k x) (q x) (n x) (w x)) :=
  Stream.total .rules d (constant C 0) (constant C 0) b g
    (Address.width b hk) (Address.width c hq)

theorem defaultIndex (b : Num C k) (c : Num C q)
    (hk : ∀ x, 0 < k x) (hq : ∀ x, 0 < q x)
    (d : Emit C (fun x => rulesOf (a x) (w x))) (n : Num C (fun x => (a x).rules.length)) :
    Num C (fun x => (a x).fallback.val) := by
  have t := skipRules b c hk hq d n
  have e (x : X) := ruleBoundary (k x) (q x) (a x).rules (endOf (a x) (w x))
  simp only [rulesOf,series,e] at t
  exact (Address.read (i:=fun x => (a x).fallback) c t).1

def behind {k q : Nat} (a : Guarded.Program k q) (i : Fin a.rules.length) (w : Word) :=
  series (a.rules.drop (i.val+1)) ++ endOf a w

def targetBits {k q : Nat} (a : Guarded.Program k q) (i : Fin a.rules.length) (w : Word) :=
  putIndex (a.rules.get i).2 [] ++ behind a i w

theorem ruleAt {i : (x : X) → Fin (a x).rules.length}
    (b : Num C k) (c : Num C q) (hk : ∀ x, 0 < k x) (hq : ∀ x, 0 < q x)
    (d : Emit C (fun x => rulesOf (a x) (w x))) (n : Num C (fun x => (i x).val)) :
    Emit C (fun x => Wire.put ((a x).rules.get (i x)).1 (targetBits (a x) (i x) (w x))) ∧
    Num C (fun x => ((a x).rules.get (i x)).2.val) := by
  have t := skipRules b c hk hq d n
  have e (x : X) : pastRules (k x) (q x) (i x).val (rulesOf (a x) (w x)) =
      Wire.put ((a x).rules.get (i x)).1 (targetBits (a x) (i x) (w x)) := by
    unfold rulesOf series
    rw [item _ (ruleBoundary (k x) (q x)) _ (i x)]
    change (Wire.put _ [] ++ putIndex _ []) ++ _ = _
    rw [List.append_assoc,← Wire.append,List.nil_append]
    rfl
  simp only [e] at t
  have u := (Reader.physical b hk t).2
  simp only [Reader.suffix_put] at u
  exact ⟨t,(Address.read (i:=fun x => ((a x).rules.get (i x)).2) c u).1⟩

end ATL.Complexity.Implicit.Access
