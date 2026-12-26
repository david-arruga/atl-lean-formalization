import ATL.Encoding.GuardedCubeGrowth
import ATL.Encoding.GuardedActiveGame
import ATL.Encoding.GuardedNamedWorst

/-! REP-005(1). Same target class and same full-coverage condition
in both bounds. Player and atom counts can vary with the input.
This statement concerns the printed size of unshared tests. -/
namespace ATL.Encoding.Guarded.Active
open Compression

def Uniform (m b : Nat) :=
  ∀ (k p q : Nat) (hk : 0 < k), 0 < p → 0 < q →
    ∀ r : Fin q → GameRow k p q, mass r = m →
      ∃ (t : Nat) (rs : Fin t → Sparse.Named k p t) (R : Fin q → Fin t → Prop),
        (game hk r).toModel.AlternatingBisimulation (Sparse.model rs) R ∧
        (∀ s, ∃ y, R s y) ∧ (∀ y, ∃ s, R s y) ∧
        t + sum (fun i => formulaSize (rs i).program) ≤ b

theorem upper (m : Nat) : Uniform m (2*(m*(m.log2+1))) := by
  intro k p q hk hp hq r eq
  subst m
  let x : Input := ⟨⟨k,hk⟩,⟨p,hp⟩,⟨q,hq⟩,⟨0,hq⟩,out r⟩
  refine ⟨q,(Minimum.named x).rows,Eq,?_,fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,trees r⟩
  exact through_eq (whole r hk).2.2.2.2 (Minimum.same_game x)

theorem lower (m b : Nat) (h : 2 ≤ m) (u : Uniform m b) :
    m*(m.log2+1) ≤ 24*b := by
  obtain ⟨k,hk,q,r,s,eq,lo⟩ := Cube.sparse_all m h
  obtain ⟨t,rs,R,a,c,_,v⟩ := u k k q hk hk (Nat.zero_lt_of_lt s.isLt) r eq
  obtain ⟨z,e⟩ := c s
  have p := local_le (fun i => formulaSize (rs i).program) z
  exact Nat.le_trans (lo t rs z R a e) (Nat.mul_le_mul_left _
    (Nat.le_trans p (Nat.le_trans (Nat.le_add_left ..) v)))

theorem worst (m : Nat) (h : 2 ≤ m) :
    Uniform m (2*(m*(m.log2+1))) ∧ (∀ b, Uniform m b → m*(m.log2+1) ≤ 24*b) :=
  ⟨upper m,fun b => lower m b h⟩

end ATL.Encoding.Guarded.Active
