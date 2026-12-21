import ATL.Encoding.RelationPotential

namespace ATL.Encoding.Listed.Relation.Reader

theorem before (s : State) (n : Nat) (live : ∀ j, j < n → halted (drive j s) = false) :
    n + rank (drive n s) ≤ rank s := by
  induction n with
  | zero => simp [drive]
  | succ n ih =>
    have prev := ih fun j h => live j (by omega)
    have h := decrease (drive n s) (live n (by omega))
    rw [plus n 1,drive,drive]
    omega

/-- Linear time includes failed reads. The cap occupies a fixed unary
allowance in the initial configuration and is never scanned at exit. -/
theorem linear (K : Nat) (w : Word) :
    ∃ n, n ≤ 13*w.length+1 ∧ First (boot K w) (wanted K w) n := by
  obtain ⟨n,_,h⟩ := first K w
  have b := before (boot K w) n h.2.2
  exact ⟨n,Nat.le_trans (Nat.le_add_right ..) b,h⟩

theorem deadline (K : Nat) (w : Word) :
    drive (13*w.length+1) (boot K w) = wanted K w := by
  obtain ⟨n,a,b,stop,_⟩ := linear K w
  rw [← Nat.add_sub_of_le a,plus,b,fixed _ stop]

/-- Observable output of the syntax pass, before any intersection test. -/
def read (K : Nat) (w : Word) : Option Logs :=
  (drive (13*w.length+1) (boot K w)).map (·.2.2)

theorem read_iff (K : Nat) (w : Word) (l : Logs) :
    read K w = some l ↔ ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧ stackImage z = l := by
  rw [read,deadline,← parse_eq,Option.map_eq_some_iff]
  simp only [parse_iff]
  constructor
  · rintro ⟨s,⟨z,e,h,rfl⟩,rfl⟩
    exact ⟨z,e,h,rfl⟩
  · rintro ⟨z,e,h,rfl⟩
    exact ⟨_,⟨z,e,h,rfl⟩,rfl⟩

theorem read_none (K : Nat) (w : Word) :
    read K w = none ↔ ∀ z, w = pair.bits z → K < z.left.players.val := by
  rw [← reject,atDeadline,read,deadline,Option.map_eq_none_iff]

theorem malformed (K : Nat) (w : Word) (h : read K w = none) (back : Bool) :
    (limited K w back).1 = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro b g
  obtain ⟨z,e,hk,_⟩ := (limited_iff ..).mp g
  exact Nat.not_le_of_lt ((read_none ..).mp h z e) hk

end ATL.Encoding.Listed.Relation.Reader
