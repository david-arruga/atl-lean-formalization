import ATL.Complexity.ImplicitChallengeReduction

/-! The challenger changes the address width. Print every literal at the enlarged arity. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}
open Listed.Relation.VM ATSRetained.Family


def literal (l : Fin m × Bool) :=
  [false,true,true,false,false,true] ++ (putIndex l.1.castSucc [] ++
    (if l.2 then [false] else [true,false]))

def term (c : List (Fin m × Bool)) :=
  [true,false,false] ++ (c.flatMap literal ++ [false,false,false])

theorem missed_bits (c : List (Fin m × Bool)) (r : Word) :
    Wire.put (raiseGuard (Boolean.guard (Projection.missed c))) r =
      c.flatMap literal ++ [false,false,false] ++ r := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    obtain ⟨i,b⟩ := l
    change false::true::true::false::false::true::putIndex i.castSucc
      (putHeader (!b).toNat (Wire.put (raiseGuard (Boolean.guard (Projection.missed c))) r)) = _
    rw [ih]
    cases b <;> simp only [List.flatMap_cons,literal,List.append_assoc,← putIndex_append,
      List.nil_append] <;> rfl

theorem reject_bits (f : CNF.Form m) (r : Word) :
    Wire.put (raiseGuard (Boolean.guard (Projection.reject f))) r =
      f.flatMap term ++ [false,true,false,false,false,false] ++ r := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change true::false::false::Wire.put (raiseGuard (Boolean.guard (Projection.missed c)))
      (Wire.put (raiseGuard (Boolean.guard (Projection.reject f))) r) = _
    rw [missed_bits,ih]
    simp only [List.flatMap_cons,term,List.append_assoc,List.cons_append,List.nil_append]

variable {X : Type} {C : Context X} {d : X → Nat}

theorem emitLiteral (a : Num C d) {l : (x : X) → Fin (d x) × Bool}
    (h : Emit C (fun x => lit (l x))) : Emit C (fun x => literal (l x)) := by
  have b : Bit C (fun x => (l x).2) := atom_sign h
  have i : Num C (fun x => (l x).1.val) := atom_index h
  exact append (ATSRetained.Family.fixed C _) (append (ATSPromise.Address.emit (i:=fun x => (l x).1.castSucc) (plus a (constant C 1)) i)
    (branch b (ATSRetained.Family.fixed C _) (ATSRetained.Family.fixed C _)))

theorem emitTerm (a : Num C d) {c : (x : X) → List (Fin (d x) × Bool)}
    (h : ClauseOf C c) : Emit C (fun x => term (c x)) := by
  have z := h.each (f:=fun _ => literal)
    (emitLiteral (C:=ATSRetained.Family.extend h.length) (d:=fun t => d t.1) (l:=fun t => (c t.1).get t.2) (lift h.length a) h.current)
  exact append (ATSRetained.Family.fixed C _) (append z (ATSRetained.Family.fixed C _))

theorem emitGuard (a : Num C d) {f : (x : X) → CNF.Form (d x)}
    (h : FormOf C f) : Emit C (fun x => Wire.put (raiseGuard (Boolean.guard (Projection.reject (f x)))) []) := by
  have z := h.each (f:=fun _ => term)
    (emitTerm (C:=ATSRetained.Family.extend h.length) (d:=fun t => d t.1) (c:=fun t => (f t.1).get t.2) (lift h.length a) h.current)
  simp only [reject_bits,List.append_nil]
  exact append z (ATSRetained.Family.fixed C _)

end ATL.Complexity.Implicit.Hard
