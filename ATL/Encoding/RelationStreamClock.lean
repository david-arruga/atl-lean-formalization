import ATL.Encoding.RelationStreamGame

namespace ATL.Encoding.Listed.Relation.VM.Streams
open Forward

variable (x : Bare.Game)

theorem split :
    (Bare.bits x).length = x.players.val+1+(x.atoms.val+1)+(x.states.val+1)+
      indexWidth x.states.val + ((rows x).flatMap GameRow.bits).length := by
  simp only [Bare.bits,Block.positive,Block.index,List.length_append,putHeader_length,
    putIndex_length,List.length_nil,Block.seq_bits,rows,List.flatMap_map]
  unfold rowBlock
  simp only [Nat.add_zero,Nat.add_assoc]

theorem setupBound :
    setup x ≤ 2*(Bare.bits x).length^2+8*(Bare.bits x).length+14 := by
  have g := split x
  have a := Prime.width_le x.states.val (Bare.bits x).length (by omega)
  simp only [setup,Pilot.time,Bare.attach,Pilot.price,pair,List.length_reverse,Pilot.pair,
    List.length_append,putHeader_length,List.length_nil]
  omega

def budget (N : Nat) := 13*N^2+22*N+15

theorem bound : time x ≤ budget (Bare.bits x).length := by
  let N := (Bare.bits x).length
  have g := split x
  have f : (rows x).length = x.states.val := by simp [rows]
  have a := batchBound (rows x)
  have z := Nat.mul_le_mul (show 11*x.players.val+6 ≤ 11*N+6 by unfold N; omega)
    (show ((rows x).flatMap GameRow.bits).length ≤ N by unfold N; omega)
  rw [Nat.add_mul (11*N),Nat.mul_assoc 11 N,← Nat.pow_two] at z
  have h := setupBound x
  unfold N at z
  unfold time budget
  omega

/-- The suffix and the starting point survive extraction. No binary
multiplication is charged as a unit operation. -/
theorem terminal (v : Word) :
    let a := Local.install (start (Bare.bits x ++ v))
    let n := 2*time x
    let t := (Local.after prog n a).tapes
    n ≤ 2*budget (Bare.bits x).length ∧
    (∀ j, Local.stopped prog (Local.after prog j a).phase = true ↔ n ≤ j) ∧
    t.right = Physical.place v ∧ t.left = Physical.place (putIndex x.start []).reverse ∧
    t.size = Physical.place (labels x).reverse ∧ t.out = Physical.place (menus x).reverse ∧
    t.pending = Physical.place (destinations x).reverse := by
  obtain ⟨eq,h⟩ := physical x v
  refine ⟨Nat.mul_le_mul_left 2 (bound x),h,?_⟩
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end ATL.Encoding.Listed.Relation.VM.Streams
