import ATL.Complexity.SATProfileRepeat

/-! Write a separator and a field of the supplied width using a
reusable unary argument on a second track. -/
namespace ATL.Complexity.SATProfileField
open SATProfileStrip SATProfileRepeat TrackProduct DecisionLink DecisionSeq

abbrev small := size 1 1
def view := SATMatrixTape.flip (plain 1 1)
def push (z : Symbol 1) := lift view (SATProfileAppend.machine z)
def fill := SATProfileRepeat.machine (a := 1) (push (.input false))
def machine := follow (push sep) fill
def price (len w : Nat) := 2*(len+1+w)+3
def cost (len w : Nat) := 2*len+3+clock w (price len w)
def ready (s : Strip) (w : Nat) := bind (SATProfileAppend.ready s) w 0

theorem append (s : Strip) (ok : Symbol.blank ∉ s) (w i : Nat) (z : Symbol 1) :
    Call (push z) 0 (bind (SATProfileAppend.ready s) w i) (2*s.length+3)
      true 0 (bind (SATProfileAppend.ready (s ++ [z])) w i) :=
  TrackProduct.call view (arg w i) (SATProfileAppend.call z s ok)

theorem write (s : Strip) (ok : Symbol.blank ∉ s) (w : Nat) :
    ∃ t ≤ cost s.length w, Call machine 0 (ready s w) t true 0
      (ready (s ++ sep :: bits false w) w) := by
  let f := fun j => SATProfileAppend.ready (s ++ sep :: bits false j)
  have steps : Steps (a := 1) (push (.input false)) f w (price s.length w) := by
    intro j lt i
    have q := append (s ++ sep :: bits false j)
      (by simp [ok,sep,bits,List.mem_replicate]) w i (.input false)
    rw [List.append_assoc,List.cons_append,show bits false j ++ [.input false] = bits false (j+1)
      by rw [bits,bits,List.replicate_succ']] at q
    exact ⟨_,by simp only [price,List.length_append,List.length_cons,bits,List.length_replicate]; omega,q⟩
  obtain ⟨_,ht,p⟩ := SATProfileRepeat.call _ _ _ _ steps
  exact ⟨_,by unfold cost; omega,pass (append s ok w 0 sep) p⟩

end ATL.Complexity.SATProfileField
