import ATL.Encoding.ListedRadixBudget

namespace ATL.Encoding.Listed.Wire.Pull.Radix
open Schedule Block

/-- Source model for the reference tailMenus chain. Each forwarded
index costs one event. The base fetch costs one more. -/
def shift {k : Nat} (f : Fin (k+1) → Positive × Nat) (i : Fin k) :=
  let v := f i.succ
  (v.1,v.2+1)

def nested : {k : Nat} → (Fin k → Positive × Nat) → Path.Built × Nat
  | 0, _ => (⟨[[]],1,0,0⟩,0)
  | _+1, f =>
    let t := nested (shift f)
    let n := f 0
    let x := Path.expand t.1.items (List.finRange n.1.val)
    (⟨x.1,t.1.cells+x.2,t.1.actions+x.2,t.1.levels+1⟩,t.2+n.2)

theorem nested_eq {k : Nat} (d : Menus k) (depth : Nat) :
    nested (fun i => (d i,depth+1)) = (Path.build d, Path.triangle k+k*depth) := by
  induction k generalizing depth with
  | zero => simp [nested,Path.build,Path.triangle]
  | succ k ih =>
    have e : nested (shift (fun i => (d i,depth+1))) =
        (Path.build (tailMenus d),Path.triangle k + k*(depth+1)) := ih _ _
    rw [nested,e,Path.build,Path.triangle,Nat.succ_mul,Nat.mul_add]
    simp only [Prod.mk.injEq,true_and,Nat.mul_one]
    omega

theorem nested_steps {k : Nat} (d : Menus k) :
    2*(nested (fun i => (d i,1))).2 = k*(k+1) := by
  have e := nested_eq d 0
  simp [e,Path.double_triangle]

theorem one_pass {k p q : Nat} (read : Read k p q) :
    (prepare read).product.levels = k := (ready read).2.2.2.2.2.2

theorem same_product {k p q : Nat} (read : Read k p q) :
    (nested (fun i => (sizes read i,1))).1 = (prepare read).product := by
  rw [(ready read).1]
  exact congrArg Prod.fst (nested_eq (sizes read) 0)

theorem strict {k p q : Nat} (read : Read k p q) (hk : 2 ≤ k) :
    (prepare read).product.levels < (nested (fun i => (sizes read i,1))).2 := by
  rw [one_pass]
  have e := nested_steps (sizes read)
  have := Nat.mul_le_mul_left k (show 3 ≤ k+1 by omega)
  omega

theorem single_reservation (m : Mode) (n : Nat) :
    allowance m (encode (Path.single n)) = 16*(n+1)+1 := by
  have h : (Path.single n).menuEntries = n+1 := by
    change Listed.choices (Path.singletonRow (n+1)).menus + 0 = _
    simp [Listed.choices,Row.menus,Path.singletonRow,List.map_const',List.sum_replicate_nat]
  rw [allowance_source,h]
  change 8*(n+1)+8*(1*(n+1))+1 = _
  omega

end ATL.Encoding.Listed.Wire.Pull.Radix
