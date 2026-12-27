import ATL.Complexity.BlockChunk

/-! The marker scanner works at arbitrary mask width. Empty slots
produce no more output. Header and payload reads use the original tape. -/
namespace ATL.Complexity.BlockWriter
open Encoding ATL.Block ATL.Block.Input ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k p : Nat}

def scan (k p : Nat) (w : Word) (P : Word → Word) :=
  Marker.sweep k p 1 w w.length (fun _ => 2*w.length+1) P

theorem scan_eq (f : InputFormula k p) (P : Word → Word) :
    scan k p (putTree f []) P = (FlatSAT.windows f []).flatMap P := by
  obtain ⟨n,t,h,e⟩ := Marker.consume f [] 0 (putTree f []).length
    (fun _ => 2*(putTree f []).length+1) ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩ P
  have done (i : Nat) : Marker.piece k p i 0 [] (t i) P = [] := by
    have d : scanner.Path (entry k p i 0 []) 1 (pos .done [] i 0 k (indexWidth p) 0) := by
      cases i <;> exact .step rfl
    unfold Marker.piece
    rw [scanner.stable d (b:=true) rfl (by have := h.2 i; omega)]
    rfl
  have nil : Marker.sweep k p 0 [] n t P = [] := by simp [Marker.sweep,done]
  rw [nil,List.append_nil] at e
  exact e

open ATSPromise.Checked
noncomputable def direct (w : Word) :=
  let k := (players w).val
  let p := (atoms w).val
  putHeader k (putHeader 1 (preamble k (2*p+2) ++
    scan k p (FlatSAT.payloadOf w) (piece k p)))

theorem exactCode (f : InputFormula k p) (hk : 0 < k) :
    direct (encodeFormula ⟨k,p,f⟩) = encodeFormula ⟨k,1,out f⟩ := by
  have hp := FormulaInput.atoms_pos ⟨k,p,f⟩
  have a := header ⟨k,hk⟩ (putHeader p (putTree f []))
  have b := header ⟨p,hp⟩ (putTree f [])
  dsimp only [direct,encodeFormula,putFormula,players,atoms,FlatSAT.payloadOf]
  rw [a.2.1,a.2.2,b.2.1,b.2.2,scan_eq,payload,← layout]
  rfl

variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}

theorem emit (a : Num C d) (v : Num C b) (hp : ∀ i, 0 < b i) (h : Emit C w)
    {P : X → Word → Word}
    (j : Emit (extend (size h))
      (fun z => P z.1 (FlatSAT.probe (d z.1) (b z.1) (w z.1) z.2.val))) :
    Emit C (fun i => scan (d i) (b i) (w i) (P i)) := by
  unfold scan Marker.sweep
  apply enumerate (size h)
  have n := size h
  have r := port .slots (lift n a) (lift n v) (fun z => hp z.1) (lift n h) (index n)
  have l := lookup r (constant _ 0) Option.isNone
  have t (w : Word) : w[0]?.isNone = w.isEmpty := by cases w <;> rfl
  simp only [t] at l
  exact branch l (fixed _ []) j

end ATL.Complexity.BlockWriter
