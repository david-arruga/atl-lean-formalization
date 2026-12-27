import ATL.Game.Always
import ATL.Game.Until

/-! Sampling fixed points at positive intervals. The argument uses
induction and coinduction and does not assume a uniform bound on the
time at which an until objective is met. -/
namespace ATL.Block
variable {S T : Type}
abbrev Op (S : Type) := (S → Prop) → S → Prop

def Mono (F : Op S) := ∀ {P Q : S → Prop}, (∀ s, P s → Q s) → ∀ s, F P s → F Q s

def iter (F : Op S) (Y : S → Prop) : Nat → S → Prop
  | 0 => Y
  | i+1 => F (iter F Y i)

def Least (F : Op S) (X : S → Prop) : Prop :=
  (∀ s, X s ↔ F X s) ∧ ∀ Y : S → Prop, (∀ s, F Y s → Y s) → ∀ s, X s → Y s

def Greatest (F : Op S) (X : S → Prop) : Prop :=
  (∀ s, X s ↔ F X s) ∧ ∀ Y : S → Prop, (∀ s, Y s → F Y s) → ∀ s, Y s → X s

variable {F : Op S} {X : S → Prop} {D : Op T} {Y : T → Prop}

theorem iter_fixed (h : ∀ s, X s ↔ F X s) (i : Nat) : iter F X i = X := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iter,ih]; exact funext fun s => propext (h s).symm

theorem Least.sample (h : Least F X) (m : Mono F) (d : Nat) :
    Least (fun P => iter F P (d+1)) X := by
  refine ⟨fun s => by simp only [iter_fixed h.1],fun P close => ?_⟩
  let I := fun s => ∀ i ≤ d, iter F P i s
  have inv : ∀ s, F I s → I s := by
    intro s hs i hi
    cases i with
    | zero => exact close s (m (Q:=iter F P d) (fun _ a => a d (Nat.le_refl _)) s hs)
    | succ i => exact m (Q:=iter F P i) (fun _ a => a i (by omega)) s hs
  exact fun s hs => h.2 I inv s hs 0 (Nat.zero_le _)

theorem Greatest.sample (h : Greatest F X) (m : Mono F) (d : Nat) :
    Greatest (fun P => iter F P (d+1)) X := by
  refine ⟨fun s => by simp only [iter_fixed h.1],fun P close => ?_⟩
  let I := fun s => ∃ i ≤ d, iter F P i s
  have inv : ∀ s, I s → F I s := by
    rintro s ⟨i,hi,hs⟩
    cases i with
    | zero => exact m (P:=iter F P d) (fun _ a => ⟨d,Nat.le_refl _,a⟩) s (close s hs)
    | succ i => exact m (P:=iter F P i) (fun _ a => ⟨i,by omega,a⟩) s hs
  exact fun s hs => h.2 I inv s ⟨0,Nat.zero_le _,hs⟩

def Maps (R : S → T → Prop) (F : Op S) (D : Op T) :=
  ∀ (P : S → Prop) (Q : T → Prop), (∀ s t, R s t → P s → Q t) →
    ∀ s t, R s t → F P s → D Q t

variable {R : S → T → Prop}

theorem Least.transfer (h : Least F X) (k : Least D Y) (step : Maps R F D) :
    ∀ s t, R s t → X s → Y t := by
  let P := fun s => ∀ t, R s t → Y t
  have inv : ∀ s, F P s → P s := fun s a t r =>
    (k.1 t).mpr (step P Y (fun _ u e b => b u e) s t r a)
  exact fun s t r x => h.2 P inv s x t r

theorem Greatest.transfer (h : Greatest F X) (k : Greatest D Y) (step : Maps R F D) :
    ∀ s t, R s t → X s → Y t := by
  let Q := fun t => ∃ s, R s t ∧ X s
  have inv : ∀ t, Q t → D Q t := by
    rintro t ⟨s,r,x⟩
    exact step X Q (fun u _ e b => ⟨u,e,b⟩) s t r ((h.1 s).mp x)
  exact fun s t r x => k.2 Q inv t ⟨s,r,x⟩

end ATL.Block
