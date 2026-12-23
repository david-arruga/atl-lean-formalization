import ATL.Encoding.ArrivalCommonKeys

namespace ATL.Encoding.Listed.Forward.Common.Minimum

def rowBits {k p u : Nat} (hp : 0 < p) (e : Entry k p u) :=
  ((field k p u hp).bits e).length

theorem cost (d : Table) :
    (encode d).length = d.players.val + d.atoms.val + d.states.val + d.keys.val + 4 +
      indexWidth d.states.val + d.states.val * indexWidth d.keys.val +
      ((List.finRange d.keys.val).map fun i => rowBits d.atoms.property (d.dict i)).sum := by
  simp only [encode,List.length_append,Shared.ref_length,Field.positive,Field.dest,Block.positive,
    Block.index,putHeader_length,putIndex_length,List.length_nil,directory,Field.directory,
    List.length_flatMap,rowBits]
  omega

theorem rekey (g : Bare.Game) (d : Table)
    (same : Bare.expand (restore d) = Bare.expand (Bare.table g)) :
    g.states.val ≤ d.keys.val ∧ (encode (compact g)).length ≤ (encode d).length := by
  let x := Bare.attach g
  obtain ⟨k,p,u,q,b,f,D⟩ := d
  simp only [Bare.expand,restore,Source.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl,_,rows,_⟩ := same
  have eq := eq_of_heq rows
  let F (i : State x) := f (x.game.number (.start i))
  have lift (i : State x) : unpack (D (F i)) = row x i := by
    have e := congrFun eq (x.game.number (.start i))
    change unpack (D (F i)) = row x (project x (x.game.number (.start i))) at e
    rwa [Forward.start] at e
  have inj (i j : State x) (h : F i = F j) : i = j := by
    apply distinct x
    rw [← lift,← lift,h]
  have key : g.states.val ≤ q.val := key_count F inj
  have bits : ((List.finRange x.states.val).map fun i =>
      rowBits x.atoms.property (entry x i)).sum ≤
      ((List.finRange q.val).map fun j => rowBits x.atoms.property (D j)).sum := by
    apply Nat.le_trans _ (inject_sum F inj (fun j => rowBits x.atoms.property (D j)))
    apply GameBounds.sum_mono
    intro i
    unfold entry
    rw [← lift]
    exact bits_le _ _
  refine ⟨key,?_⟩
  rw [cost,cost]
  apply Nat.add_le_add _ bits
  have w := Nat.mul_le_mul_left (Bare.table g).states.val (Preamble.mono _ _ key)
  change g.players.val + g.atoms.val + (Bare.table g).states.val + g.states.val + 4 +
      indexWidth (Bare.table g).states.val + (Bare.table g).states.val * indexWidth g.states.val ≤
    g.players.val + g.atoms.val + (Bare.table g).states.val + q.val + 4 +
      indexWidth (Bare.table g).states.val + (Bare.table g).states.val * indexWidth q.val
  omega

end ATL.Encoding.Listed.Forward.Common.Minimum
