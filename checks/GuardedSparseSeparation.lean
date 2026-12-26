import ATL.Encoding.GuardedSparseSeparation

namespace ATL.Encoding.Guarded

example (c d threshold : Nat) :
    ∃ (k : Nat) (hk : 0 < k) (q : Nat) (r : Fin q → GameRow k k q) (s : Fin q),
      let m := q + sum (fun i => entries (r i).menus)
      threshold ≤ m ∧
      ∀ (t : Nat) (rs : Fin t → Sparse.Named k k t) (z : Fin t) (R : Fin q → Fin t → Prop),
        (game hk r).toModel.AlternatingBisimulation (Sparse.model rs) R →
        R s z → c * m + d < Compression.formulaSize (rs z).program := by
  obtain ⟨k,hk,q,r,s,lo,h⟩ := Cube.no_sparse_linear (c+1) (threshold+d)
  refine ⟨k,hk,q,r,s,Nat.le_trans (Nat.le_add_right ..) lo,?_⟩
  intro t rs z R b rel
  have v := h t rs z R b rel
  rw [Nat.succ_mul] at v
  omega

end ATL.Encoding.Guarded
