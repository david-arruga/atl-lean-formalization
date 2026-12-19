import ATL.Encoding.ListedHeaderScan

namespace ATL.Encoding.Listed.Wire.Pull.Header
open Arithmetic Local

variable {α β : Type}

def project (f : α → β) (j : Job α) : Job β :=
  ⟨⟨(j.trace.out.1.map (fun v => (f v.1,v.2)),j.trace.out.2),
    j.trace.bits,j.trace.slots⟩,j.work⟩

theorem project_bind {γ : Type} (f : β → γ) (x : Job α) (g : α → Word → Job β) :
    project f (bindJ x g) = bindJ x (fun a r => project f (g a r)) := by
  unfold bindJ project
  cases x.trace.out.1 with
  | none => rfl
  | some v => cases v; rfl

theorem out_value (s : Scan) (p : Block.Positive) (r : Word)
    (h : s.out = some (p,r)) : s.n = p.val := by
  unfold Scan.out at h
  obtain ⟨v,_,e⟩ := Option.bind_eq_some_iff.mp h
  split at e
  · cases e; rfl
  · contradiction

def cacheOf (s : Scan) (valid : s.prev = (build (s.n-1)).digits)
    (p : Block.Positive) (r : Word) (h : s.out = some (p,r)) : Cache p.val :=
  make p.val s.prev (by rw [← out_value _ _ _ h]; exact valid)

def stage (w : Word) (f : (p : Block.Positive) → Cache p.val → Word → Job α × Nat) :
    Job α × Nat :=
  let s := scan w
  match e : s.out with
  | none => (⟨⟨(none,1),s.bits,0⟩,{}⟩,s.n+s.counter.visits)
  | some (p,r) =>
    let c := cacheOf s (scan_build w).2 p r e
    let y := f p c r
    (⟨⟨(y.1.trace.out.1,1+y.1.trace.out.2),s.bits+y.1.trace.bits,
      y.1.trace.slots⟩,y.1.work⟩,s.n+s.counter.visits+c.size+y.2)

theorem stage_project (w : Word) (π : α → β)
    (f : (p : Block.Positive) → Cache p.val → Word → Job α × Nat)
    (g : Block.Positive → Word → Job β)
    (h : ∀ p c r, project π (f p c r).1 = g p r) :
    project π (stage w f).1 = bindJ (free (positive w)) g := by
  rw [← trace_eq]
  simp only [stage,bindJ,free,Scan.trace]
  split
  · rename_i e; rw [e]; rfl
  · rename_i p r e
    generalize cacheOf (scan w) (scan_build w).2 p r e = c
    simp only [e,← h p c r]
    simp [project,add]

theorem stage_bound (w : Word)
    (f : (p : Block.Positive) → Cache p.val → Word → Job α × Nat)
    (h : ∀ p c r, (f p c r).2 ≤ 4*r.length) : (stage w f).2 ≤ 4*w.length := by
  have cap := extra_le w
  simp only [stage]
  split
  · rename_i e
    simp only [Scan.extra,e,Option.isSome_none,Bool.false_eq_true,if_false] at cap
    have := consumed w
    omega
  · rename_i p r e
    have exactBits := (positive_ok w).exactBits p r (by rw [← (positive_ok w).erase,← trace_eq]; exact e)
    rw [← trace_eq] at exactBits
    change (scan w).bits + r.length = w.length at exactBits
    simp only [Scan.extra,e,Option.isSome_some,if_true] at cap
    have j := h p (cacheOf (scan w) (scan_build w).2 p r e) r
    change (scan w).n + (scan w).counter.visits + (pad (scan w).prev).length +
      (f p (cacheOf (scan w) (scan_build w).2 p r e) r).2 ≤ _
    omega

end ATL.Encoding.Listed.Wire.Pull.Header
