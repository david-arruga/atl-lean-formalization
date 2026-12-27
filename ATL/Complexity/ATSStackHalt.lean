import ATL.Complexity.ATSStackSimulation

/-! No early physical halt is concealed by sampling at sweep boundaries.
The cell preceding every new boundary is visited in a nonhalting return
state. Final stack contents are available at the first physical halt. -/
namespace ATL.Complexity.ATSStack.Program
open Listing
variable {Q K A : Type} [Listing Q] [Listing K] [Listing A] {P : Program Q K A}
  {w : List Bool} {t : Nat} {x : Int} {r : State Q K A} {l : Nat}

theorem Ready.before_next (h : P.Ready w t x r l) (live : P.answer r.control = none) :
    P.compile.observe w (t + (2*l+2)) = none := by
  obtain ⟨q,es,cmd⟩ : ∃ q es, P.instruction r.control (tops r.stacks) = (q,es) :=
    ⟨_,_,rfl⟩
  cases l with
  | zero => have := h.pos; omega
  | succ i =>
    have a := (h.sweep live cmd (Nat.lt_succ_self i)).turn h.fits
    have b := a.walk (Nat.le_succ _)
    rw [show t + (2*i.succ+2) = t+1+i+2+(i+1) from by omega,
      Machine.observe,b.control]
    change P.out (read (code _)) = _
    rw [read_code]; rfl

variable (P)

def FirstHalt (w : List Bool) (i : Nat) (b : Bool) :=
  P.observe w i = some b ∧ ∀ j < i, P.observe w j = none

theorem reach (w : List Bool) {i : Nat} {b : Bool} (h : P.observe w i = some b) :
    ∃ j ≤ i, P.FirstHalt w j b ∧ P.run w j = P.run w i := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,⟨h,by simp⟩,rfl⟩
  | succ i ih =>
    cases a : P.observe w i with
    | none =>
      refine ⟨_,Nat.le_refl _,⟨h,?_⟩,rfl⟩
      intro j hj
      cases g : P.observe w j with
      | none => rfl
      | some c =>
        have obs := (P.compile_observe w j).trans g
        have u := P.compile.persists obs (elapsed_mono _ (show j ≤ i from by omega))
        rw [P.compile_observe,a] at u; contradiction
    | some c =>
      have frozen : P.run w (i+1) = P.run w i := by
        unfold observe at a
        rw [run,tick,a]
      unfold observe at h
      rw [frozen] at h
      obtain ⟨j,hj,hb,eq⟩ := ih h
      exact ⟨j,by omega,hb,eq.trans frozen.symm⟩

theorem ready_before (w : List Bool) (i : Nat) (h : ∀ j < i, P.observe w j = none) :
    P.Ready w (elapsed w.length i) (i : Int) (P.run w i) (max w.length 1+i) := by
  induction i with
  | zero => simpa [elapsed,run] using P.initial_ready w
  | succ i ih =>
    rw [elapsed_succ,run,Int.natCast_succ]
    exact (ih (fun j hj => h j (by omega))).advance (h i (by omega))

theorem compile_first {i : Nat} {b : Bool} (h : P.FirstHalt w i b) :
    P.compile.FirstHalt w (elapsed w.length i) b := by
  refine ⟨(P.compile_observe w i).trans h.1,?_⟩
  intro t ht
  cases i with
  | zero => simp [elapsed] at ht
  | succ i =>
    rw [elapsed_succ] at ht
    have a := P.ready_before w i (fun j hj => h.2 j (by omega))
    have c := a.before_next (h.2 i (by omega))
    cases e : P.compile.observe w t with
    | none => rfl
    | some r =>
      have g := P.compile.persists e
        (show t ≤ elapsed w.length i + (2 * (max w.length 1+i)+2) from by omega)
      rw [c] at g; contradiction

theorem compile_first_iff (w : List Bool) (t : Nat) (b : Bool) :
    P.compile.FirstHalt w t b ↔
      ∃ i, P.FirstHalt w i b ∧ t = elapsed w.length i := by
  constructor
  · intro h
    have le : t ≤ elapsed w.length t := by
      exact Nat.le_mul_of_pos_right _ (by omega)
    have a := P.compile.persists h.1 le
    rw [P.compile_observe] at a
    obtain ⟨i,_,e,_⟩ := P.reach w a
    exact ⟨i,e,(P.compile.firstHalt_unique h (P.compile_first e)).1⟩
  · rintro ⟨i,h,rfl⟩
    exact P.compile_first h

end ATL.Complexity.ATSStack.Program
