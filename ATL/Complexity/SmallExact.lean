import ATL.Complexity.SmallPrefix

/-! No assumption of a valid query. The recognized language is the
set of one-bit game blocks followed by arbitrary words. -/
namespace ATL.Complexity.SmallExact
open Encoding Block SmallRows

def body (k p : Nat) (q : Positive) (s : Fin q.val)
    (rows : Fin q.val → GameRow k p q.val) (r : Word) :=
  positive.bits q ++ ((index q.val).bits s ++
    (((rowBlock k p q.val).seq q.val).bits rows ++ r))

theorem exact_body (k p : Nat) (w r : Word) :
    parse k p w = some r ↔ ∃ q : Positive, q.val ≤ 2 ∧ ∃ s rows, w = body k p q s rows r := by
  rw [patterns]
  constructor
  · rintro (⟨t,rfl,h⟩ | ⟨b,t,rfl,h⟩)
    · obtain ⟨rows,rfl⟩ := (RowScan.rows k p 1 ..).mp h
      exact ⟨⟨1,by decide⟩,by decide,⟨0,by decide⟩,rows,rfl⟩
    · obtain ⟨rows,rfl⟩ := (RowScan.rows k p 2 ..).mp h
      cases b
      · exact ⟨⟨2,by decide⟩,by decide,⟨0,by decide⟩,rows,rfl⟩
      · exact ⟨⟨2,by decide⟩,by decide,⟨1,by decide⟩,rows,rfl⟩
  · rintro ⟨⟨q,pos⟩,le,⟨s,lt⟩,rows,rfl⟩
    dsimp only at le lt
    have e : q = 1 ∨ q = 2 := by omega
    rcases e with rfl | rfl
    · have : s = 0 := by omega
      subst s
      exact Or.inl ⟨_,rfl,(RowScan.rows k p 1 ..).mpr ⟨rows,rfl⟩⟩
    · have : s = 0 ∨ s = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inr ⟨false,_,rfl,(RowScan.rows k p 2 ..).mpr ⟨rows,rfl⟩⟩
      · exact Or.inr ⟨true,_,rfl,(RowScan.rows k p 2 ..).mpr ⟨rows,rfl⟩⟩

theorem exact_parse (w r : Word) :
    SmallPrefix.parse w = some r ↔ ∃ k p q : Positive, q.val ≤ 2 ∧ ∃ s rows,
      w = positive.bits k ++ (positive.bits p ++ body k.val p.val q s rows r) := by
  constructor
  · intro h
    simp only [SmallPrefix.parse,bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨k,a⟩,x,⟨p,b⟩,y,z⟩ := h
    obtain ⟨q,le,s,rows,e⟩ := (exact_body k.val p.val b r).mp z
    dsimp only at y
    exact ⟨k,p,q,le,s,rows,by rw [(positive.exactRead ..).mp x,(positive.exactRead ..).mp y,e]⟩
  · rintro ⟨k,p,q,le,s,rows,rfl⟩
    rw [SmallPrefix.on_headers,exact_body]
    exact ⟨q,le,s,rows,rfl⟩

theorem encoded (x : GameInput) (le : x.states.val ≤ 2) :
    SmallPrefix.parse (encodeGame x) = some (putTree x.formula []) :=
  (exact_parse ..).mpr ⟨x.players,x.atoms,x.states,le,x.start,x.rows,rfl⟩

theorem prefix_inP : InP (fun w => (SmallPrefix.parse w).isSome = true) := by
  apply InP.of_bound (T := fun n => 33*(n+4)^2) _ 132 2
  · intro n
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
    omega
  · refine ⟨_,_,SmallPrefix.machine,fun w => ?_⟩
    obtain ⟨t,le,h,_⟩ := SmallPrefix.complete w
    exact ⟨t,le,_,h,Iff.rfl⟩

end ATL.Complexity.SmallExact
