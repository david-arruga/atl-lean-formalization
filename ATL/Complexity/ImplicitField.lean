import ATL.Complexity.ImplicitGuard

/-! Exact suffix recovery at all depths and a field interface
for reuse by the ordered rule list. Its single attempt counts a
field invocation, without pricing the internal tree traversal. -/
namespace ATL.Complexity.Implicit.Wire
open Encoding Guarded Listed ScanCost
variable {k : Nat}

theorem exactScan (n : Nat) (w : Word) (g : Guard k) (r : Word)
    (e : scan k n w = some (g,r)) : w = put g r := by
  induction n generalizing w g r with
  | zero => contradiction
  | succ n ih =>
    unfold scan at e
    split at e <;> try contradiction
    · cases e; rfl
    all_goals simp only [bind,Option.bind_eq_some_iff] at e
    · obtain ⟨⟨i,u⟩,a,⟨v,t⟩,b,h⟩ := e
      cases h
      dsimp only at b
      rw [(readIndex_iff ..).mp a,(readHeader_iff ..).mp b,put]
    · obtain ⟨⟨f,t⟩,a,h⟩ := e
      cases h
      rw [ih _ _ _ a,put]
    all_goals
      obtain ⟨⟨f,u⟩,a,⟨g,t⟩,b,h⟩ := e
      cases h
      dsimp only at b
      rw [ih _ _ _ a,ih _ _ _ b,put]

def field (k : Nat) : Field (Guard k) where
  bits g := put g []
  run w := attempt (scan k w.length w)
  exactRead w g r := by
    change scan k w.length w = some (g,r) ↔ _
    rw [← append,List.nil_append]
    exact ⟨exactScan _ _ _ _,by rintro rfl; apply consume; rw [length]; omega⟩
  bounded w := by
    apply charge
    intro g r e
    rw [exactScan _ _ _ _ e,length]
    have := positive g
    omega

def program (k q : Nat) : Field (Guarded.Program k q) :=
  (((field k).pair (Field.dest q)).list.pair (Field.dest q)).iso
    (fun p => (p.rules,p.fallback)) (fun a => ⟨a.1,a.2⟩) (fun _ => rfl) (fun _ => rfl)

def row (k p q : Nat) (hp : 0 < p) : Field (Guarded.Row k p q) :=
  ((Field.labels p hp).pair ((Field.positive.directory k).pair (program k q))).iso
    (fun r => (r.labels,r.menus,r.program)) (fun a => ⟨a.1,a.2.1,a.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)

end ATL.Complexity.Implicit.Wire
