import ATL.Satisfiability.BlockSyntax
import ATL.Satisfiability.BlockMenus
import ATL.Completeness.FiniteModel

/-! Decode arbitrary satisfying targets. Keep the whole state type
and relate only states satisfying the frame. The invariant guarantees
closure at block endpoints, so unused states need no special treatment. -/
namespace ATL.Block
variable {A T : Type} {p d : Nat} (N : Model A T (Fin 1))

theorem all_next (f : One A) (s : T) :
    N.Satisfies (.next empty f) s ↔ ∀ j, N.Satisfies f (N.next s j) :=
  (N.satisfies_next_iff_cpre ..).trans (N.cpre_empty_iff ..)

theorem scheduled {s : T} (h : N.Satisfies (.next empty (schedule d)) s) :
    clear N.toGame (N.Satisfies mark) d s ∧
    power N.toGame empty (N.Satisfies mark) (d+1) s := by
  induction d generalizing s with
  | zero => exact ⟨trivial,(N.satisfies_next_iff_cpre ..).mp h⟩
  | succ d ih =>
    have step := (all_next N _ _).mp h
    simp only [schedule,N.satisfies_conj] at step
    exact ⟨fun j => ⟨(step j).1,(ih (step j).2).1⟩,
      (N.cpre_empty_iff ..).mpr (fun j => (ih (step j).2).2)⟩

theorem power_map {G : Game A T} (C : A → Prop) {P Q W : T → Prop} {s : T}
    (h : power G empty W d s) (f : ∀ t, W t → P t → Q t) :
    power G C P d s → power G C Q d s := by
  induction d generalizing s with
  | zero => exact f s h
  | succ d ih =>
    rintro ⟨m,g⟩
    exact ⟨m,fun j e => ih ((G.cpre_empty_iff ..).mp h j) (g j e)⟩

theorem boundaries {s : T} (h : N.Satisfies (frame d) s) :
    clear N.toGame (N.Satisfies mark) d s ∧
    power N.toGame empty (N.Satisfies (frame d)) (d+1) s := by
  obtain ⟨m,b⟩ := (N.satisfies_conj ..).mp h
  let V := N.Satisfies (law d)
  have g : N.safe empty V s := b
  have step := (N.satisfies_imp ..).mp (N.safe_postfixed g).1 m
  obtain ⟨gap,last⟩ := scheduled N step
  have keep (i : Nat) (t : T) (u : N.safe empty V t) :
      power N.toGame empty (N.safe empty V) i t := by
    induction i generalizing t with
    | zero => exact u
    | succ i ih => exact N.cpre_mono empty ih (N.safe_postfixed u).2
  exact ⟨gap,power_map empty last (fun t a e => (N.satisfies_conj ..).mpr ⟨a,e⟩)
    (keep _ _ g)⟩

noncomputable def decoded (p : Nat) : Model A T (Fin p) where
  toGame := plans N.toGame (width p)
  label t i := N.Satisfies (xs empty bit (slot i)) t

def same (d : Nat) (s t : T) := s = t ∧ N.Satisfies (frame d) t

theorem decoding (p : Nat) : Sample (decoded N p).toGame N.toGame
    (N.Satisfies mark) (2*p+2) (same N (2*p+2)) where
  hit := by rintro _ _ ⟨rfl,h⟩; exact ((N.satisfies_conj ..).mp h).1
  gap := by rintro _ _ ⟨rfl,h⟩; exact (boundaries N h).1
  forth := by
    rintro C P Q f s t ⟨rfl,h⟩
    unfold decoded
    dsimp only
    rw [plans_pre]
    exact power_map C (boundaries N h).2 (fun u b => f u u ⟨rfl,b⟩)
  back := by
    rintro C P Q f s t ⟨rfl,h⟩
    unfold decoded
    dsimp only
    rw [plans_pre]
    exact power_map C (boundaries N h).2 (fun u b => f u u ⟨rfl,b⟩)

theorem recover (f : Formula A (Fin p)) {t : T} (h : N.Satisfies (translate f) t) :
    (decoded N p).Satisfies f t := by
  obtain ⟨b,c⟩ := (N.satisfies_conj ..).mp h
  exact (truth _ N (decoding N p) (by rintro i s t ⟨rfl,_⟩; rfl)
    f t t ⟨rfl,b⟩).mpr c

theorem inverse {k : Nat} (f : Formula (Fin k) (Fin p))
    (h : FiniteSatisfiable (translate f)) : FiniteSatisfiable f := by
  obtain ⟨q,M,t,g⟩ := h
  exact finiteSatisfiable_of_satisfies M.players_pos f.baseAtom _ (recover M.toModel f g)

end ATL.Block
