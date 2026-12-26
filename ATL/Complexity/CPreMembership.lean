import ATL.Complexity.CPreFamily

/-! No caller-supplied witness or favorable parse. On an encoded row,
success is exactly the original one-state predecessor query. Conversely
every valid row can occur in a finite CGS. -/
namespace ATL.CPreCircuit
open Net MoveTable
variable {k q p r : Nat}

def encode (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q) :=
  prepend k q p (raw C S t)

theorem encoded_iff (hk : 0 < k) (hq : 0 < q) (hp : 2 ≤ p)
    (C : Fin k → Bool) (S : Fin q → Bool) (t : Fin (p^k) → Fin q) :
    (family (length k q p)).eval (encode C S t) = true ↔ Guarantees (by omega : 0 < p) C S t := by
  have pos : 0 < p := by omega
  have e := prepend_matches k q p (raw C S t)
  rw [family_iff,encode]
  constructor
  · rintro ⟨i,j,l,shape,tag,ok⟩
    obtain ⟨rfl,rfl,rfl⟩ := unique tag e
    rw [prepend_tail,← raw_language,checked_iff] at ok
    exact ok
  · intro h
    refine ⟨k,q,p,⟨hk,hq,hp,rfl⟩,e,?_⟩
    rw [prepend_tail,← raw_language,checked_iff]
    exact h

theorem family_game (G : FiniteCGS k q r) (s : Fin q) (hp : 2 ≤ p)
    (e : ∀ a, G.moveCount s a = p) (C : Fin k → Bool) (S : Fin q → Bool) :
    (family (length k q p)).eval (encode C S (table G s e (by omega))) = true ↔
      G.toModel.cpre (fun a => C a = true) (fun u => S u = true) s :=
  (encoded_iff G.players_pos (Nat.zero_lt_of_lt s.isLt) hp C S _).trans
    (guarantees_iff G s e _ C S)

def realize (hk : 0 < k) (hp : 0 < p) (t : Fin (p^k) → Fin q) : FiniteCGS k q 0 where
  players_pos := hk
  label _ := Fin.elim0
  moveCount _ _ := p
  moves_pos _ _ := hp
  transition _ j := t (childIndex j)

theorem realize_table (hk : 0 < k) (hp : 0 < p) (t : Fin (p^k) → Fin q) (s : Fin q) :
    table (realize hk hp t) s (fun _ => rfl) hp = t := by
  funext i
  change t (childIndex (profileOfIndex hp i)) = t i
  rw [index_profile]

theorem realized_iff (hk : 0 < k) (hp : 0 < p) (t : Fin (p^k) → Fin q)
    (s : Fin q) (C : Fin k → Bool) (S : Fin q → Bool) :
    Guarantees hp C S t ↔
      (realize hk hp t).toModel.cpre (fun a => C a = true) (fun u => S u = true) s := by
  have h := guarantees_iff (realize hk hp t) s (fun _ => rfl) hp C S
  rw [realize_table] at h
  exact h

end ATL.CPreCircuit
