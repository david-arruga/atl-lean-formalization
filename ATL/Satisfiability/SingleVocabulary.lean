import ATL.Satisfiability.SingleMenus

/-! Relate the numbered interface to the countable variable set of
RS19. Index zero denotes the first propositional variable. The falsity
tag is not an atom. -/
namespace ATL.SingleArena
open Block.Paper
variable {k p : Nat} {S A B E : Type}

def rename (r : B → E) : Expr (Fin k) B → Expr (Fin k) E
  | .atom a => .atom (r a)
  | .bot => .bot
  | .imp f g => .imp (rename r f) (rename r g)
  | .next C f => .next C (rename r f)
  | .always C f => .always C (rename r f)
  | .until C f g => .until C (rename r f) (rename r g)

theorem revalue (D : Arena k S A) (V : E → S → Prop) (r : B → E) (f : Expr (Fin k) B) :
    D.models V (rename r f) = D.models (fun b => V (r b)) f := by
  induction f with
  | atom | bot => rfl
  | imp f g ih jh | «until» _ f g ih jh => rw [rename,Arena.models,Arena.models,ih,jh]
  | next _ f ih | always _ f ih => rw [rename,Arena.models,Arena.models,ih]

theorem fresh (pos : 0 < k) {r : B → E} (inj : ∀ a b, r a = r b → a = b)
    (f : Expr (Fin k) B) : Satisfiable pos (rename r f) ↔ Satisfiable pos f := by
  constructor
  · rintro ⟨S,A,D,V,s,h⟩
    rw [revalue] at h
    exact ⟨S,A,D,_,s,h⟩
  · rintro ⟨S,A,D,V,s,h⟩
    let W := fun x t => ∃ a, r a = x ∧ V a t
    have e : (fun b => W (r b)) = V := by
      funext b t
      exact propext ⟨fun ⟨a,u,v⟩ => inj a b u ▸ v,fun v => ⟨b,rfl,v⟩⟩
    refine ⟨S,A,D,W,s,?_⟩
    rw [revalue,e]
    exact h

def printed (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :=
  Satisfiable pos (rename Fin.val f)

theorem printed_iff (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :
    printed pos f ↔ Sat pos f :=
  (fresh pos (r:=Fin.val) (fun _ _ => Fin.ext) f).trans (finiteMenus pos f)

theorem original (pos : 0 < k) (f : Expr (Fin k) Nat) :
    printed pos (one f) ↔ Satisfiable pos f :=
  (printed_iff pos _).trans ((equivalent pos f).trans (finiteMenus pos f).symm)

end ATL.SingleArena
