import ATL.Encoding.GuardedSeparation

/-! Two singleton guards overlap at 11. The earlier conjunction
handles that point. All four edges must still be paid for. -/
namespace ATL.Encoding.Guarded.Cube.Tests

private def p : Program 2 4 :=
  ⟨[(.conj (.atom 0 1) (.atom 1 1),3),(.atom 0 1,1),(.atom 1 1,2)],0⟩

private def w := order (fun _ x => x.toNat) 0 p.rules
private def degree (u : Fin 2 → Bool) := sum (rising w u)
private def bitsOf (a b : Bool) : Fin 2 → Bool := fun i => if i = 0 then a else b

#guard degree (bitsOf true true) == 2
#guard degree (bitsOf true false) == 1
#guard degree (bitsOf false true) == 1
#guard degree (bitsOf false false) == 0
#guard ((vertices 2).map degree).sum == 4
#guard ((vertices 2).map fun u => fee 0 (w u) p.rules).sum == 5
#guard Compression.formulaSize p == 6
#guard (vertices 0).length == 1
#guard (vertices 4).length == 16
#guard 17 + sum (fun i => entries ((rows 4 i).menus)) == 49
#guard (vertices 4).all fun u => (List.finRange 4).all fun a =>
  (rows 4 ((root 4).next (indices u))).labels[a.val] == u a

end ATL.Encoding.Guarded.Cube.Tests
