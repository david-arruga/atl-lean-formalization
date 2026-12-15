import ATL.Complexity.Decision

/-! Exact live segments of the one-tape decision machine. The last
configuration may be live or halted. No frozen tick counts as progress. -/
namespace ATL.Complexity.TickPath

variable {n a : Nat} {M : Machine n a} {x y z : Config n a} {t u : Nat}

inductive Path (M : Machine n a) : Config n a → Nat → Config n a → Prop
  | refl (x : Config n a) : Path M x 0 x
  | cons {x z : Config n a} {t : Nat} (live : M.answer x.control = none)
      (tail : Path M (M.tick x) t z) : Path M x (t+1) z

theorem step (h : M.answer x.control = none) : Path M x 1 (M.tick x) :=
  .cons h (.refl _)

theorem join (h : Path M x t y) (g : Path M y u z) : Path M x (t+u) z := by
  induction h with
  | refl => simpa
  | cons live _ ih => rw [Nat.succ_add]; exact .cons live (ih g)

theorem at_time {w : List Bool} (h : Path M x t y) (e : M.run w u = x) :
    M.run w (u+t) = y ∧ ∀ s, u ≤ s → s < u+t → M.observe w s = none := by
  induction h generalizing u with
  | refl => exact ⟨e,by intros; omega⟩
  | @cons x z t live tail ih =>
    obtain ⟨last,before⟩ := ih (u := u+1) (by rw [Machine.run,e])
    rw [show u+(t+1) = u+1+t by omega]
    refine ⟨last,fun s le lt => ?_⟩
    by_cases h : s = u
    · rw [Machine.observe,h,e,live]
    · exact before s (by omega) lt

theorem halt {w : List Bool} {b : Bool} (h : Path M (M.initial w) t y)
    (last : M.answer y.control = some b) :
    M.FirstHalt w t b ∧ M.run w t = y := by
  obtain ⟨e,before⟩ := at_time (w := w) (u := 0) h rfl
  rw [Nat.zero_add] at e before
  exact ⟨⟨by rw [Machine.observe,e,last],fun s => before s (Nat.zero_le _)⟩,e⟩

theorem from_run (M : Machine n a) (w : List Bool) (t : Nat)
    (before : ∀ s < t, M.observe w s = none) :
    Path M (M.initial w) t (M.run w t) := by
  induction t with
  | zero => exact .refl _
  | succ t ih => exact join (ih (fun s lt => before s (by omega))) (step (before t (by omega)))

theorem first_iff (M : Machine n a) (w : List Bool) (t : Nat) (b : Bool) :
    M.FirstHalt w t b ↔ ∃ y, Path M (M.initial w) t y ∧ M.answer y.control = some b :=
  ⟨fun h => ⟨_,from_run M w t h.2,h.1⟩,fun ⟨_,path,final⟩ => (halt path final).1⟩

end ATL.Complexity.TickPath
