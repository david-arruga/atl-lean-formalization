import ATL.Encoding.GuardedCharge
import ATL.Encoding.GuardedEmbedding
import ATL.Encoding.GuardedSupply

/-! REP-005(1). Uniform linear growth fails with variable signatures
when a full table entry costs one, every guard occurrence is charged,
and the result must match the root. This leaves keyed table input,
a fixed number of players and shared Boolean circuits separate. -/
namespace ATL.Encoding.Guarded.Cube
open Compression
variable {k t : Nat}

theorem distinct (u : Fin k → Bool) (a : Fin k) : u ≠ flip a u := by
  intro e
  have h := congrFun e a
  simp [flip] at h

theorem required (p : Program k t) (f : Fin k → Bool → Nat)
    (inj : ∀ u v : Fin k → Bool,
      choose (point f u) p.fallback p.rules = choose (point f v) p.fallback p.rules → u = v) :
    k * 2^k ≤ 2 * (p.rules.map fun z => z.1.size).sum := by
  let w := order f 0 p.rules
  have uniq (u v) (e : w u = w v) : u = v :=
    inj u v (same_hit _ _ _ _ _ e)
  have diff (u a) : w u ≠ w (flip a u) := fun e => distinct u a (uniq _ _ e)
  obtain ⟨xs,n,_,c⟩ := count w diff
  have h : (xs.map w).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {u v} ne e => ne (uniq u v e)) n
  have v := fees (xs.map w) h 0 p.rules
  rw [List.map_map] at v
  apply Nat.le_trans c
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (GameBounds.sum_mono xs _ _ (outgoing f 0 p.rules)) v

theorem any_root {q : Nat} (hk : 0 < k) (r : Fin q → GameRow k k q) (s : Fin q)
    (h : ∀ (a : Fin k) (b : Bool),
      (game hk r).toModel.cpre (fun i => i = a) (fun u => (r u).labels[a.val] = b) s)
    (r' : Fin t → Row k k t) (z : Fin t) (R : Fin q → Fin t → Prop)
    (b : (game hk r).toModel.AlternatingBisimulation
      (game hk fun i => (r' i).expand).toModel R) (rel : R s z) :
    k * 2^k ≤ 2 * formulaSize (r' z).program := by
  obtain ⟨f,v⟩ := embed hk r s h r' z R b rel
  exact Nat.le_trans (required (r' z).program f v) (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- The factor can exceed any prescribed constant at arbitrarily
large sizes. The conclusion already holds for the single related
target row, regardless of the total number of target states. -/
theorem no_uniform_linear (c threshold : Nat) :
    ∃ (k : Nat) (hk : 0 < k) (q : Nat) (r : Fin q → GameRow k k q) (s : Fin q),
      let m := q + sum (fun i => entries (r i).menus)
      threshold ≤ m ∧
      ∀ (t : Nat) (r' : Fin t → Row k k t) (z : Fin t) (R : Fin q → Fin t → Prop),
        (game hk r).toModel.AlternatingBisimulation
          (game hk fun i => (r' i).expand).toModel R →
        R s z → c * m < formulaSize (r' z).program := by
  let n := 8*c+threshold+1
  have hk : 0 < n := Nat.succ_pos _
  refine ⟨n,hk,2^n+1,rows n,0,?_⟩
  dsimp only
  rw [mass]
  have z := Nat.lt_two_pow_self (n := n)
  have p := Nat.two_pow_pos n
  constructor
  · have : threshold ≤ n := by unfold n; omega
    omega
  intro t r' y R b rel
  have lo := any_root hk (rows n) 0 (forces n hk) r' y R b rel
  have v := Nat.mul_lt_mul_of_pos_right (show 8*c < n by unfold n; omega) p
  have u := Nat.mul_le_mul_left c (show 3*2^n+1 ≤ 4*2^n by omega)
  rw [Nat.mul_assoc] at v
  rw [Nat.mul_left_comm] at u
  omega

end ATL.Encoding.Guarded.Cube
