import ATL.Encoding.RelationLabels

namespace ATL.Encoding.Listed.Relation.Reader
open ScanCost

theorem pairRun {α β : Type} {a : Port} {C D : Nat} {w : Word} {o : Logs}
    {f : Field α} {g : Field β} {p q r : PC}
    (h : Reads C p w o a f (fun _ => q))
    (j : ∀ u l, List.length u ≤ w.length → Reads D q u l a g (fun _ => r)) :
    Reads (C+D) p w o a (f.pair g) (fun _ => r) := by
  apply bindRead h
  · intro e; simp only [Field.pair,erase,e,Option.bind_none,target]
  intro x t e
  have := suffix (Nat.le_refl _) e
  have b := j t (save a (f.bits x) o) (by omega)
  unfold Reads at b
  simp only [Field.pair,erase,e,Option.bind_some]
  cases y : (g.run t).1 with
  | none => rw [y] at b; exact b
  | some z =>
    rw [y] at b
    simp only [Option.bind_some,success,target,save_append]
    exact b

theorem isoRun {α β : Type} {a : Port} {C : Nat} {w : Word} {o : Logs}
    {f : Field α} {p r : PC} (out : β → α) (back : α → β)
    (l : ∀ b, back (out b) = b) (j : ∀ x, out (back x) = x)
    (h : Reads C p w o a f (fun _ => r)) :
    Reads C p w o a (f.iso out back l j) (fun _ => r) := by
  unfold Reads at *
  simp only [Field.iso,erase]
  cases e : (f.run w).1 with
  | none => rw [e] at h; exact h
  | some x =>
    rw [e] at h
    simp only [Option.bind_some,success,target,j]
    exact h

theorem reset (a : Port) (k p j i : Nat) (d w : Word) (o : Logs) :
    Trace (i+1) (atPC (.reset ⟨⟨a,k,p⟩,j⟩ d i) w o)
      (atPC (.rows ⟨⟨a,k+i,p⟩,j⟩ d) w o) := by
  induction i generalizing k with
  | zero => exact Trace.one rfl
  | succ i ih =>
    rw [show k+i.succ = k+1+i by omega]
    exact Trace.next rfl (ih _)

def directoryCost (B : Nat) := B*(menuCost B+1)+(B+2)
def rowCost (B : Nat) := (2*B+2)+directoryCost B
def rowsCost (B : Nat) := B*(rowCost B+1)+1

variable (a : Port) (k p q B : Nat) (hq : 0 < q) (cap : q ≤ B) (hk : k ≤ B)
include hq cap hk

theorem menus (j : Nat) (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Reads (directoryCost B) (.menus ⟨⟨a,k,p⟩,j⟩ (ceiling q) 0) w o a
      ((Wire.menu q).directory k) (fun _ => .rows ⟨⟨a,k,p⟩,j⟩ (ceiling q)) := by
  have h := repeatRun (Wire.menu q) a
    (fun n i => .menus ⟨⟨a,n,p⟩,j⟩ (ceiling q) i)
    (fun n i => .menu ⟨⟨a,n,p⟩,j⟩ (ceiling q) i 0) B (menuCost B)
    (fun _ _ _ _ => rfl) (fun n i => menu ⟨⟨a,n,p⟩,j⟩ i q B hq cap) k 0 w o hw
  rw [Nat.zero_add] at h
  unfold Reads directoryCost
  rw [directoryTarget]
  apply Trace.join (h.more (Nat.mul_le_mul_right _ hk))
  cases ((Wire.menu q).readN k w).1 with
  | none => exact Trace.refl _ _
  | some v =>
    have g := reset a 0 p j k (ceiling q) v.2 (save a (v.1.flatMap (Wire.menu q).bits) o)
    rw [Nat.zero_add] at g
    exact (Trace.next rfl g).more (by omega)

theorem row (hp : 0 < p) (pl : p ≤ B) (j : Nat) (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Reads (rowCost B) (.labels ⟨⟨a,k,p⟩,j⟩ (ceiling q) 0) w o a
      (Wire.row k p q hp) (fun _ => .rows ⟨⟨a,k,p⟩,j⟩ (ceiling q)) := by
  unfold Wire.row rowCost
  apply isoRun
  apply pairRun
  · exact Trace.more (labelRun a k p j hp (ceiling q) w o) (by omega)
  · intro u l hu
    exact menus a k p q B hq cap hk j u l (by omega)

theorem rows (hp : 0 < p) (pl : p ≤ B) (w : Word) (o : Logs) (hw : w.length ≤ B) :
    Reads (rowsCost B) (.rows ⟨⟨a,k,p⟩,q⟩ (ceiling q)) w o a
      ((Wire.row k p q hp).directory q) (fun _ => .clear ⟨a,k,p⟩ (ceiling q)) := by
  have h := repeatRun (Wire.row k p q hp) a
    (fun n _ => .rows ⟨⟨a,k,p⟩,n⟩ (ceiling q))
    (fun n _ => .labels ⟨⟨a,k,p⟩,n⟩ (ceiling q) 0) B (rowCost B)
    (fun _ _ _ _ => rfl) (fun n _ => row a k p q B hq cap hk hp pl n) q 0 w o hw
  unfold Reads rowsCost
  rw [directoryTarget]
  apply Trace.join (h.more (Nat.mul_le_mul_right _ cap))
  cases ((Wire.row k p q hp).readN q w).1 with
  | none => exact Trace.refl _ _
  | some => exact Trace.one rfl

end ATL.Encoding.Listed.Relation.Reader
