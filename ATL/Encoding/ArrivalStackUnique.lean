import ATL.Encoding.ArrivalStackBatch

/-! The run relation fixes both the output and the sum of first
halting times. Extraction of a stack from its tape is unambiguous. -/
namespace ATL.Encoding.Listed.Forward.Physical
open Stack
variable {k p : Nat}

theorem injective {s t : Word} (h : place s = place t) : s = t := by
  induction s generalizing t with
  | nil =>
    have e := congrArg scan h
    rw [top,top] at e
    cases t <;> first | rfl | contradiction
  | cons b s ih =>
    have e := congrArg scan h
    rw [top,top] at e
    cases t with
    | nil => contradiction
    | cons d t =>
      have f : b = d := Option.some.inj e
      have g := congrArg (fun z => move z ⟨none,.left⟩) h
      rw [pop,pop] at g
      rw [f,ih g]

theorem One.unique {u c o z z' t t'} {y : Generate.Prepared k p}
    (h : One u c y o z t) (g : One u c y o z' t') : z = z' ∧ t = t' := by
  have e := Nat.le_antisymm ((h.2 t').mp ((g.2 t').mpr (Nat.le_refl _)))
    ((g.2 t).mp ((h.2 t).mpr (Nat.le_refl _)))
  subst t'
  exact ⟨injective (congrArg (fun m => m.tapes.out) (h.1.symm.trans g.1)),rfl⟩

theorem Batch.unique {u c o z z' t t'} {rs : List (Generate.Prepared k p)}
    (h : Batch u c rs o z t) (g : Batch u c rs o z' t') : z = z' ∧ t = t' := by
  induction h generalizing z' t' with
  | nil => cases g; exact ⟨rfl,rfl⟩
  | cons a _ ih =>
    cases g with
    | cons b rest =>
      obtain ⟨rfl,rfl⟩ := a.unique b
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem measured {w : Word} {y : Generate.Ready} (h : Generate.parse w = some y)
    {z t} (g : Batch (Generate.capacity y).val (Wire.Pull.Header.build y.keys.val) y.batches [] z t) :
    drive (Generate.capacity y).val (Wire.Pull.Header.build y.keys.val) y.batches [] = some z ∧
    t = 2*MenuControl.ticks w ∧ t ≤ 204*w.length^3 + 2*w.length := by
  obtain ⟨_,e,r⟩ := execution w y h
  obtain ⟨rfl,rfl⟩ := g.unique r
  exact ⟨e,rfl,by have := (MenuControl.all_words w).2; omega⟩

end ATL.Encoding.Listed.Forward.Physical
