import ATL.Encoding.RelationGroupPair

namespace ATL.Encoding.Listed.Relation.VM.Indexed
open Forward Physical Validation

variable {K : Nat}
def budget (K B : Nat) := Numbers.budget K B + 1 + (2*(B+1)+1+Rows.budget (work K B))

def menu (x : Source) := place (Streams.menus (Consumer.image x))
def dest (x : Source) := place (Numeral.unary (Numeral.tape (Consumer.image x)))

theorem one {u v : Block.Positive} {q : Nat} (X : Board u v q) (a : Fin u.val → Bool)
    (w : Word) (e : Group.mask a = w) (ok : Valid X)
    (N : Nat) (h : 2*Wire.Pull.Project.Model.time (source X) ≤ N) :
    ∃ t, t ≤ Rows.budget N ∧
      Rows.machine.First (.row (place w) (menu (source X)) (dest (source X)) (place [])) t
        (Rows.endAt w [] (Rows.menus (table X a)).reverse) := by
  subst w
  have hm : (Group.mask a).length = (Consumer.image (source X)).players.val := by
    simp [Group.mask]; rfl
  have g := Rows.first _ _ hm
  erw [Rows.table_eq X a] at g
  exact ⟨_,Rows.bound _ _ hm N (Nat.le_trans (Unpack.emitted _ ok) (by omega)),g⟩

theorem fork (z : Instance) (cap : z.left.players.val ≤ K) (ok : legal z) :
    ∃ n, n ≤ 2*((pair.bits z).length+1)+1+Rows.budget (work K (pair.bits z).length) ∧
      (machine K).First (forward (Numbers.answer z)) n (answer z) := by
  obtain ⟨a,b⟩ := costs z K cap
  obtain ⟨i,u,l⟩ := one (lhs z) (selected z) _ (mask z) ok.1 _ a
  obtain ⟨j,v,r⟩ := one (rhs z) (selected z) _ (mask z) ok.2 _ b
  have g := Driver.sync l r rfl rfl (machine K) (State.join (saved z))
    (fun _ _ => rfl) (fun _ _ => rfl)
  let f := State.split (K := K) (saved z) (menu (source (lhs z))) (menu (source (rhs z)))
    (dest (source (lhs z))) (dest (source (rhs z)))
  have t := (Copies.halves z.mask.toList).thenRun (machine K) f (splitLink _ _ _ _ _) (fun _ => rfl) g
  have len := (Relation.both z).1.players
  exact ⟨2*(z.mask.toList.length+1)+1+max i j,
    Nat.add_le_add (by rw [Vector.length_toList]; omega) (Nat.max_le.mpr ⟨u,v⟩),t⟩

theorem first (K : Nat) (w : Word) :
    ∃ t, t ≤ budget K w.length ∧ (machine K).First (start K w) t (target K w) := by
  obtain ⟨i,a,h⟩ := Numbers.first K w
  have g : ∃ n, n ≤ 2*(w.length+1)+1+Rows.budget (work K w.length) ∧
      (machine K).First (tick (.numbers (Numbers.target K w))) n (target K w) := by
    have e : Numbers.stopped (Numbers.target K w) := h.stop
    rw [tick,if_pos e]
    unfold Numbers.target target
    cases t : permitted K w with
    | none => exact ⟨0,Nat.zero_le _,Driver.immediate _ _ rfl⟩
    | some z =>
      obtain ⟨rfl,c,ok⟩ := (permitted_iff ..).mp t
      exact fork z c ok
  obtain ⟨n,b,v⟩ := g
  exact ⟨i+1+n,by unfold budget; omega,h.thenRun (machine K) State.numbers link (fun _ => rfl) v⟩

end ATL.Encoding.Listed.Relation.VM.Indexed
