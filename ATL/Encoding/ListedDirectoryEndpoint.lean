import ATL.Encoding.ListedDirectoryBudget

namespace ATL.Encoding.Listed.Wire.Pull.Directory

/-- Successful syntax causes the image to be built even if a later
intersection fails. The suffix need not select a true formula. -/
theorem reserve_source (x : Source) :
    let s := x.states.val*(x.players.val+1)
    let w := encode x
    constructionReserve w = s*bits w.length + (s + 2*s*bits w.length) := by
  have ok : run (encode x) ≠ .malformed := by
    rw [Ne,malformed_iff,roundTrip]; simp
  have n : (compile (encode x)).slots = x.states.val*(x.players.val+1) :=
    slots_exact (prefixOf x) (putTree x.formula [])
  simp only [constructionReserve,execute_eq,Header.receipt_eq,Local.erase,Pull.result_eq,
    ok,if_false,n]

theorem covers_image (x : Source) :
    let q := x.states.val
    let k := x.players.val
    let n := q*(k+1)
    let w := encode x
    n*bits w.length + (n + construction q k) ≤ constructionReserve w := by
  have h : x.states.val*(x.players.val+1) ≤ (encode x).length :=
    by
      have cap := size_input (prefixOf x) (putTree x.formula [])
      rw [size_eq] at cap
      exact cap
  simp only [reserve_source]
  exact Nat.add_le_add_left (Nat.add_le_add_left (construction_bound _ _ _ h) _) _

def subtotal (w : Word) := Header.reserved w + constructionReserve w

theorem width_mono (B : Nat) : indexWidth B ≤ bits B :=
  (indexWidth_le_iff ..).mpr ⟨indexWidth_pos _,Nat.le_trans (Nat.le_succ B) (indexWidth_fits _)⟩

theorem global (w : Word) :
    subtotal w ≤ 2^(4*w.length+6) + (7*bits w.length+25)*w.length := by
  have a := Header.global_bound w
  have b := reserve_bound w
  have c := Nat.mul_le_mul_right w.length (width_mono w.length)
  unfold subtotal
  rw [Nat.mul_comm] at b
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at a b ⊢
  omega

theorem malformed (w : Word) (bad : decode w = none) :
    subtotal w ≤ (5*bits w.length+27)*w.length+2 := by
  have a := Header.bad_bound w bad
  have b := Nat.mul_le_mul_right (bits w.length) (Nat.le_trans (tight_slots w) (bits_range w).2)
  have c := Nat.mul_le_mul_right w.length (width_mono w.length)
  rw [Nat.mul_comm w.length] at b
  rw [subtotal,reserve_failure w bad]
  simp only [Nat.add_mul,Nat.mul_assoc] at a ⊢
  omega

theorem with_requests (x : Source) (rs : List (Nat × Nat)) :
    let w := encode x
    let g := prefixOf x
    subtotal w + bill (layout (labels g) (menus g)) rs ≤
      2^(4*w.length+6) + (7*bits w.length+25)*w.length +
      rs.length*(2*bits w.length+2) := by
  let g := prefixOf x
  have h := size_input g (putTree x.formula [])
  rw [size_eq] at h
  have le : bits (g.states.val*(g.players.val+1)) ≤ bits (encode x).length :=
    (indexWidth_le_iff ..).mpr ⟨indexWidth_pos _,Nat.le_trans (Nat.succ_le_succ h) (indexWidth_fits _)⟩
  apply Nat.add_le_add (global _)
  apply Nat.le_trans (bill_bound ..)
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _

end ATL.Encoding.Listed.Wire.Pull.Directory
