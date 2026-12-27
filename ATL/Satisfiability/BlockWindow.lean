import ATL.Satisfiability.BlockFixed
import ATL.Satisfiability.BlockPlans

/-! On interior states a guarded temporal step reduces to its
predecessor. At a boundary the local test remains in force. -/
namespace ATL.Block
variable {A S T : Type} (G : Game A S) (C : A → Prop)

def safety (P : S → Prop) : Op S := fun Y s => P s ∧ G.cpre C Y s

theorem safe_fixed (P : S → Prop) : Greatest (safety G C P) (G.safe C P) :=
  ⟨G.safe_unfold C P,G.safe_of_invariant C P⟩

theorem until_fixed (P Q : S → Prop) : Least (G.untilStep C P Q) (G.reachUntil C P Q) :=
  ⟨G.reachUntil_unfold C P Q,fun Y h _ => G.reachUntil_induction C P Q Y h⟩

theorem safe_mono (P : S → Prop) : Mono (safety G C P) :=
  fun h _ a => ⟨a.1,G.cpre_mono C h a.2⟩

theorem until_mono (P Q : S → Prop) : Mono (G.untilStep C P Q) :=
  fun h _ a => a.imp id (fun b => ⟨b.1,G.cpre_mono C h b.2⟩)

def clear (H : S → Prop) : Nat → S → Prop
  | 0 => fun _ => True
  | d+1 => fun s => ∀ j, ¬ H (G.next s j) ∧ clear H d (G.next s j)

theorem inside {H : S → Prop} (F : Op S)
    (neutral : ∀ Y s, ¬ H s → (F Y s ↔ G.cpre C Y s))
    (Y : S → Prop) (d : Nat) (s : S) (gap : clear G H d s) :
    G.cpre C (iter F Y d) s ↔ power G C Y (d+1) s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    apply G.cpre_congr_successors
    intro j
    exact (neutral _ _ (gap j).1).trans (ih _ (gap j).2)

structure Sample (D : Game A T) (H : T → Prop) (d : Nat) (R : S → T → Prop) : Prop where
  hit : ∀ s t, R s t → H t
  gap : ∀ s t, R s t → clear D H d t
  forth : ∀ B, Maps R (G.cpre B) (fun Y => power D B Y (d+1))
  back : ∀ B, Maps (fun t s => R s t) (fun Y => power D B Y (d+1)) (G.cpre B)

variable {D : Game A T} {H : T → Prop} {d : Nat} {R : S → T → Prop}
  {G} (a : Sample G D H d R)
def Agree (R : S → T → Prop) (P : S → Prop) (U : T → Prop) :=
  ∀ s t, R s t → (P s ↔ U t)

include a

theorem Sample.next {P : S → Prop} {U : T → Prop} (p : Agree R P U) :
    Agree R (G.cpre C P) (power D C U (d+1)) :=
  fun s t r => ⟨a.forth C P U (fun x y e => (p x y e).mp) s t r,
    a.back C U P (fun y x e => (p x y e).mpr) t s r⟩

theorem Sample.always {P : S → Prop} {U : T → Prop} (p : Agree R P U) :
    Agree R (G.safe C P) (D.safe C (fun t => H t → U t)) := by
  let V := fun t => H t → U t
  let F := safety D C V
  have eq (Y : T → Prop) (s t) (r : R s t) :
      iter F Y (d+1) t ↔ P s ∧ power D C Y (d+1) t := by
    have neutral : ∀ Z t, ¬ H t → (F Z t ↔ D.cpre C Z t) :=
      fun _ _ n => and_iff_right (fun h => (n h).elim)
    exact and_congr ((imp_iff_right (a.hit s t r)).trans (p s t r).symm)
      (inside D C F neutral Y d t (a.gap s t r))
  have g := safe_fixed G C P
  have b := (safe_fixed D C V).sample (safe_mono D C V) d
  intro s t r
  constructor
  · exact g.transfer b (R:=R) (fun X Y h x y e z =>
      (eq Y x y e).mpr ⟨z.1,a.forth C X Y h x y e z.2⟩) s t r
  · apply b.transfer g (R:=fun t s => R s t) _ t s r
    intro Y X h y x e z
    obtain ⟨u,v⟩ := (eq Y x y e).mp z
    exact ⟨u,a.back C Y X h y x e v⟩

theorem Sample.until {P Q : S → Prop} {U V : T → Prop} (p : Agree R P U) (q : Agree R Q V) :
    Agree R (G.reachUntil C P Q)
      (D.reachUntil C (fun t => H t → U t) (fun t => H t ∧ V t)) := by
  let W := fun t => H t → U t
  let Z := fun t => H t ∧ V t
  let F := D.untilStep C W Z
  have eq (Y : T → Prop) (s t) (r : R s t) :
      iter F Y (d+1) t ↔ Q s ∨ P s ∧ power D C Y (d+1) t := by
    have neutral : ∀ X t, ¬ H t → (F X t ↔ D.cpre C X t) := by
      intro X t n
      simp [F,Game.untilStep,W,Z,n]
    exact or_congr ((and_iff_right (a.hit s t r)).trans (q s t r).symm)
      (and_congr ((imp_iff_right (a.hit s t r)).trans (p s t r).symm)
        (inside D C F neutral Y d t (a.gap s t r)))
  have g := until_fixed G C P Q
  have b := (until_fixed D C W Z).sample (until_mono D C W Z) d
  intro s t r
  constructor
  · apply g.transfer b (R:=R) _ s t r
    intro X Y h x y e z
    exact (eq Y x y e).mpr (z.imp id (fun f => ⟨f.1,a.forth C X Y h x y e f.2⟩))
  · apply b.transfer g (R:=fun t s => R s t) _ t s r
    intro Y X h y x e z
    exact ((eq Y x y e).mp z).imp id (fun f => ⟨f.1,a.back C Y X h y x e f.2⟩)

end ATL.Block
