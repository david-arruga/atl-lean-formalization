import ATL.Encoding.ArrivalCommonRadixDriverCost

namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
open RadixRow
variable (x : GameInput) (s : State x) (a : Player x) (i : Act x s a)

/-- Two further traversals of each code word: send to the directory
accumulator and reverse the complete stream. Include the output reversal. -/
def charge (c : Command) := cost c + 2*(code c).length + (bits c).length
def bill (cs : List Command) := (cs.map charge).sum

theorem account (cs : List Command) :
    bill cs + 2 = steps cs + 2*(cs.flatMap code).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [bill,steps,RadixRow.total,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.length_append,charge] at ih ⊢
    omega

theorem payload : (Stride.plan x s a i).word.length ≤ 3*(B x)^2 := by
  let d := (x.rows s).menus
  have count : Blocks.before d a * Blocks.after d a ≤ entries d := by
    rw [Blocks.factor d a]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (d a).property)
  have size := Nat.le_trans count (Nat.le_trans (GameBounds.local_entries x s)
    (Measure.scale x).2.2.1)
  have le := Nat.mul_le_mul size (rowFits x s).width
  rw [← Nat.pow_two] at le
  have := (Measure.scale x).2.2.2.2.1
  have := (rowFits x s).positive
  rw [Stream.word_length]
  change Blocks.before d a * Blocks.after d a * (1+indexWidth x.game.copies.length)+1 ≤ _
  rw [Nat.mul_add,Nat.mul_one]
  unfold B at *
  omega

theorem preparation : Setup.prepare (Setup.args x s a i) ≤ 71*(B x)^2 := by
  let z := Setup.args x s a i
  obtain ⟨hx,hy⟩ := Setup.fits x s a i
  rw [Setup.exact_setup _ hx hy]
  have f := rowFits x s
  have k := f.players
  have b := f.offset
  have w := f.width
  have pos := f.positive
  have le := (Measure.scale x).2.2.2.2.1
  have n := (Measure.scale x).2.2.2.1
  rw [Compiler.volume] at n
  have e : degree x s ≤ B x :=
    Nat.le_trans (GameBounds.local_entries x s) (Measure.scale x).2.2.1
  have h := Setup.row_work x s a i
  have p := Nat.mul_le_mul k e
  change z.x < x.game.copies.length at hx
  change z.y < x.game.copies.length at hy
  have q := Nat.mul_le_mul (show z.x+z.y ≤ 2*B x by unfold B; omega) w
  rw [Nat.mul_assoc,← Nat.pow_two] at q
  rw [← Nat.pow_two] at p
  rw [Nat.mul_add,Nat.mul_assoc 3,Nat.mul_left_comm _ 7,Nat.mul_comm _ 4] at h
  change z.work + (z.x+z.y)*(2*indexWidth x.game.copies.length+5)+7 ≤ _
  rw [Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_comm _ 5]
  change z.work ≤ _ at h
  unfold B at *
  omega

theorem cellCost : charge (.cell (request x s a i)) ≤ 335*(B x)^2 := by
  have l : (code (.cell (request x s a i))).length ≤ 65*B x :=
    (price (rowFits x s) a i.val i.isLt).1
  have p := preparation x s a i
  have g := Stream.cost_bound _ (Stream.valid_plan x s a i)
  have h := delta (.cell (request x s a i))
  have e : lower (.cell (request x s a i)) = .cell (Stride.plan x s a i) := by
    simp only [lower,request,Setup.target_eq]
  have v := same (.cell (request x s a i))
  rw [e,Stream.bits] at v
  rw [e] at h
  rw [Stream.bits] at g
  have r := payload x s a i
  have u : setup (.cell (request x s a i)) ≤ 71*(B x)^2 := p
  have le : B x ≤ (B x)^2 := (Measure.scale x).2.2.2.2.1
  rw [charge,← v]
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
