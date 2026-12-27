import ATL.Satisfiability.SingleArena

/-! The common action set can realize any numbered frame. This
direction preserves the point, observations and all compatible plays.
In the opposite direction only satisfiability is needed. -/
namespace ATL.SingleArena
open Model.Moore Block.Paper
variable {k : Nat} {S B : Type} (F : Frame k S)

def numbered : Arena k S Nat where
  act i s a := a < F.count s i
  live i s := ⟨0,F.positive s i⟩
  δ s j := F.next s (fun i => ⟨(j i).val,(j i).property⟩)

def move {C : Fin k → Prop} {s : S} (m : (i : Fin k) → C i → Fin (F.count s i)) :
    (numbered F).Move C s := fun i h => ⟨(m i h).val,(m i h).isLt⟩

theorem step (V : S → B → Prop) {C : Fin k → Prop} {s t : S}
    (m : (F.model V).CoalitionMove C s) :
    (numbered F).out s (move F m) t ↔ (F.model V).moveOutcome C s m t := by
  constructor
  · rintro ⟨j,h,e⟩
    exact ⟨fun i => ⟨(j i).val,(j i).property⟩,
      fun i hi => Fin.ext (congrArg Subtype.val (h i hi)),e⟩
  · rintro ⟨j,h,e⟩
    refine ⟨fun i => ⟨(j i).val,(j i).isLt⟩,
      fun i hi => Subtype.ext (congrArg Fin.val (h i hi)),?_⟩
    exact e

theorem force (V : S → B → Prop) (C : Fin k → Prop) (s : S) (P : (Nat → S) → Prop) :
    (∃ σ : (numbered F).Strategy C, ∀ π, (numbered F).paths s σ π → P π) ↔
      ∃ H : (F.model V).Strategy C, ∀ π, (F.model V).Outcome C s H π → P π := by
  constructor
  · rintro ⟨σ,h⟩
    let H : (F.model V).Strategy C := fun xs t i hi =>
      ⟨(σ i hi xs t).val,(σ i hi xs t).property⟩
    exact ⟨H,fun π o => h π ⟨o.1,fun n => (step F V (H (Game.past π n) (π n))).mpr (o.2 n)⟩⟩
  · rintro ⟨H,h⟩
    exact ⟨fun i hi xs t => move F (H xs t) i hi,
      fun π o => h π ⟨o.1,fun n => (step F V _).mp (o.2 n)⟩⟩

theorem numbered_truth (V : S → B → Prop) (f : Expr (Fin k) B) :
    (numbered F).models (fun a s => V s a) f = holds (F.model V).toGame V f := by
  induction f with
  | atom | bot => rfl
  | imp f g ih jh => rw [Arena.models,holds,ih,jh]
  | next C f ih =>
    rw [Arena.models,holds,ih]
    funext s
    apply propext
    constructor
    · rintro ⟨m,h⟩
      let u : (F.model V).CoalitionMove C s := fun i hi => ⟨(m i hi).val,(m i hi).property⟩
      exact ⟨u,fun j e => h _ ((step F V u).mpr ⟨j,e,rfl⟩)⟩
    · rintro ⟨u,h⟩
      refine ⟨move F u,fun t o => ?_⟩
      obtain ⟨j,e,rfl⟩ := (step F V u).mp o
      exact h j e
  | always C f ih =>
    rw [Arena.models,holds,ih]
    exact funext fun s => propext (force F V C s (fun π => ∀ n, holds (F.model V).toGame V f (π n)))
  | «until» C f g ih jh =>
    rw [Arena.models,holds,ih,jh]
    exact funext fun s => propext (force F V C s (fun π =>
      ∃ n, holds (F.model V).toGame V g (π n) ∧ ∀ j < n, holds (F.model V).toGame V f (π j)))

def Satisfiable (_pos : 0 < k) (f : Expr (Fin k) B) : Prop :=
  ∃ (S A : Type) (D : Arena k S A) (V : B → S → Prop) (s : S), D.models V f s

/-- Finiteness of the menus on the right is a conclusion about a
witness. We do not trim the menus of an arbitrary infinite model. -/
theorem finiteMenus (pos : 0 < k) (f : Expr (Fin k) B) :
    Satisfiable pos f ↔ Sat pos f := by
  constructor
  · rintro ⟨S,A,D,V,s,h⟩
    let W : S → Option B → Prop := fun t a => a.elim False (fun b => V b t)
    let M : Model (Fin k) S (Option B) := ⟨D.game,W⟩
    have e : M.Satisfies (lower f) s := by
      rw [lower_truth M (fun t a => V a t) (fun _ _ => rfl)]
      rw [Arena.truth] at h
      exact h
    exact (lower_sat pos f).mp (concurrent_of_moore (moore_of_satisfies pos M e))
  · rintro ⟨S,F,V,s,h⟩
    exact ⟨S,Nat,numbered F,fun a t => V t a,s,by rw [numbered_truth]; exact h⟩

theorem embedding (pos : 0 < k) (f : Expr (Fin k) B) :
    Satisfiable pos (one f) ↔ Satisfiable pos f := by
  rw [finiteMenus,finiteMenus,equivalent]

end ATL.SingleArena
