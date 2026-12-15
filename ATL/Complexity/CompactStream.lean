import ATL.Complexity.StrideCleanup

/-! No internal field markers in either boundary configuration.
Two endpoints and one distance marker suffice. The original word
and the entire adjacent vector are unchanged. -/
namespace ATL.Complexity.CompactStream
open Encoding FieldDirectory FieldCell DecisionLink DecisionSeq RegionPass GameStream

abbrev machine := follow StrideHandoff.machine (follow StreamLoop.machine StrideCleanup.machine)

def layout (d : FieldDirectory.Row) (xs : Word) : Layer := fun j =>
  ⟨if j = d.start then .first else if j = finish d then .last else .plain,
    if j = StrideTape.limit d then some true else
      if j < d.start then none else xs[(j-d.start).toNat]?,none⟩

theorem same (d : FieldDirectory.Row) (xs : Word) (h : d.clock = true) :
    StrideHandoff.stage d d.start xs = layout d xs := by
  funext j
  simp [layout,StrideHandoff.stage,HitPrefix.layer,StrideTape.initial,h,StrideTape.limit]

theorem budget (N a b : Nat) (le : b ≤ N) :
    (b-a)*(4*b+6)+(b-a+1)+(14*(N+2)^3+(2*(b-a)+1)) ≤ 17*(N+2)^3 := by
  have p := Nat.mul_le_mul (show b-a ≤ N+2 by omega) (show 4*b+6 ≤ 4*(N+2) by omega)
  rw [Nat.mul_left_comm,← Nat.pow_two] at p
  have f := Nat.mul_le_mul_right ((N+2)^2) (show 2 ≤ N+2 by omega)
  rw [Nat.mul_comm (N+2),← Nat.pow_succ] at f
  change 2*(N+2)^2 ≤ (N+2)^3 at f
  have e : 3*N+2 ≤ 2*(N+2)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
    omega
  omega

variable (x : GameInput) (s : Fin x.states.val) (r : Report x.states.val)

def image (xs : Word) := tape (layout (row true x s) xs) (HitField.source (encodeGame x) r)

theorem call :
    let i := WordAddress.start x s
    ∃ t ≤ 17*((encodeGame x).length+2)^3,
      Call machine i (image x s r []) t true i (image x s r (GameQuery.hits x s r)) := by
  let d := row true x s
  let v := HitField.source (encodeGame x) r
  let xs := GameQuery.hits x s r
  obtain ⟨t,a,p⟩ := StrideHandoff.call d v rfl
  obtain ⟨u,b,g⟩ := GameStream.call true x s r
  have z := StrideCleanup.call d v xs
  rw [same d [] rfl] at p
  rw [StrideCleanup.current,same d xs rfl] at z
  exact ⟨_,Nat.le_trans (Nat.add_le_add a (Nat.add_le_add b (Nat.le_refl _)))
    (budget _ _ _ (endBound true x s)),pass p (pass g z)⟩

theorem output (n : Nat) (h : n < (GameQuery.hits x s r).length) :
    let i := WordAddress.start x s
    (read (image x s r (GameQuery.hits x s r) (i+n : Nat))).1.out =
      some (GameQuery.hits x s r)[n] := by
  let d := row true x s
  have l : n < d.count := by rw [GameQuery.length] at h; exact h
  have a : d.start+d.count ≤ finish d := room d d.count
  have b := StrideTape.beyond d
  dsimp only
  rw [image,tape,unpack]
  change (layout d (GameQuery.hits x s r) (d.start+n : Nat)).out = _
  simp only [layout,if_neg (by omega : (↑(d.start+n : Nat) : Int) ≠ StrideTape.limit d),
    if_neg (by omega : ¬ (↑(d.start+n : Nat) : Int) < d.start),
    show ((↑(d.start+n : Nat) : Int)-d.start).toNat = n by omega,List.getElem?_eq_getElem h]

end ATL.Complexity.CompactStream
