import ATL.Encoding.ArrivalMenuTime

/-! Sum the actual first-completion times over row invocations. -/
namespace ATL.Encoding.Listed.Forward.MenuControl
open Tags Wire.Pull.Header Slices
variable {k p : Nat}

def elapsed (u : Nat) : Nat → List (Part k p) → Nat
  | _,[] => 0
  | b,r::rs => duration u b r + elapsed u (b+entries r.menus) rs

theorem sandwich (u b : Nat) (rs : List (Part k p)) (h : b+volume rs ≤ u) :
    let v := (Tape.directory u (build b) rs).visits
    v ≤ elapsed u b rs ∧ elapsed u b rs ≤ 17*v + rs.length := by
  induction rs generalizing b with
  | nil => simp [Tape.directory,elapsed]
  | cons r rs ih =>
    change b + (entries r.menus + volume rs) ≤ u at h
    obtain ⟨l,g⟩ := ih (b+entries r.menus) (by omega)
    have a := lower u b r (by omega)
    have c := limit u b r (by omega)
    rw [Tape.directory,elapsed]
    simp only [Tape.next,List.length_cons]
    omega

def ticks (w : Word) : Nat :=
  match Slices.parse w with
  | none => 0
  | some y => elapsed (Slices.capacity y).val y.keys.val y.rows

theorem all_words (w : Word) :
    (Tape.report w).2.2 ≤ ticks w ∧ ticks w ≤ 102*w.length^3 + w.length := by
  have v := (Tape.bounds w).2
  rw [Tape.report,Slices.parse_eq] at v
  rw [ticks,Tape.report,Slices.parse_eq]
  cases e : decodeGame w with
  | none => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | some x =>
    rw [e] at v
    obtain ⟨a,b⟩ := sandwich (Slices.capacity (view x)).val x.states.val (parts x) (Nat.le_refl _)
    have f : (parts x).length ≤ w.length := by simpa [parts] using (GameBounds.decoded e).states
    simp only [Option.map_some,Tape.assemble,view] at v ⊢
    exact ⟨a,Nat.le_trans b (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left 17 v)
      (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)) f)⟩

theorem sharp (n : Nat) :
    let w := encodeGame (Diagonal.game n)
    w.length^3 ≤ 15^3*ticks w :=
  Nat.le_trans (Tape.diagonal n) (Nat.mul_le_mul_left _ (by
    rw [Generate.erase]
    exact (all_words _).1))

end ATL.Encoding.Listed.Forward.MenuControl
