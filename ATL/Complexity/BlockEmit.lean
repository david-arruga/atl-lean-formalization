import ATL.Complexity.BlockScan

/-! Uniform printing for variable player and atom counts. All
repetitions are driven by physically produced unary counters. -/
namespace ATL.Complexity.BlockWriter
open Encoding ATL.Block ATSPromise ATSRetained.Family
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}

theorem copyEmit (a : Num C d) (v : Emit C w) :
    Emit C (fun i => copies (d i) (w i)) :=
  enumerate a (f:=fun i _ => w i) (lift a v)

theorem blankEmit (a : Num C d) : Emit C (fun i => blank (d i)) := by
  have e (k : Nat) : copies k [false] = blank k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show copies (k+1) [false] = false :: copies k [false] by
        simp [copies,List.finRange_succ,List.flatMap_map],ih]
      exact List.replicate_succ.symm
  simpa only [e] using copyEmit a (fixed C [false])

theorem andEmit (v : Emit C w) : Emit C (fun i => andLeft (w i)) :=
  append (append (fixed C _) v) (fixed C _)

theorem beginEmit (a : Num C d) : Emit C (fun i => start (d i)) :=
  append (append (fixed C _) (append (fixed C _) (blankEmit a))) (fixed C _)

theorem preambleEmit (a : Num C d) (v : Num C b) :
    Emit C (fun i => preamble (d i) (2*b i+2)) := by
  have z := blankEmit a
  have s := beginEmit a
  have step : Emit C (fun i => tick (d i)) :=
    append (andEmit (append (fixed _ _) s)) (append (fixed _ _) z)
  have loop := copyEmit (plus (product (constant C 2) v) (constant C 2)) step
  exact andEmit (append (append (append (append (append (andEmit s)
    (append (fixed _ _) z)) (append (fixed _ _) s)) (append (fixed _ _) z)) loop) s)

theorem pieceEmit (a : Num C d) (v : Num C b) (hp : ∀ i, 0 < b i) (h : Emit C w) :
    Emit C (fun i => piece (d i) (b i) (w i)) := by
  have r := (Destination.read v hp (FlatSAT.tailRead h)).2.1
  have f := ATSCell.take a (FlatSAT.tailRead h)
  have count := fun {n : X → Nat} (t : Num C n) => plus (product (constant C 2) t) (constant C 3)
  have s := beginEmit a
  have imp : Emit C (fun i => implies (start (d i))) := append (fixed _ _) s
  apply append (andEmit s)
  exact Marker.chooseWord (FlatSAT.tagTest h false false false)
    (append (copyEmit (count r) (append (fixed _ _) (blankEmit a))) (fixed _ _))
    (Marker.chooseWord (FlatSAT.tagTest h false false true) (fixed _ _)
    (Marker.chooseWord (FlatSAT.tagTest h false true false) (fixed _ _)
    (Marker.chooseWord (FlatSAT.tagTest h false true true)
      (copyEmit (count v) (append (fixed _ _) f))
    (Marker.chooseWord (FlatSAT.tagTest h true false false)
      (append (append (fixed _ _) f) imp) (append (append (fixed _ _) f) imp)))))

open ATSPromise.Checked

theorem directEmit (h : Emit C w) : Emit C (fun i => direct (w i)) := by
  obtain ⟨_,k,t⟩ := dimension h
  obtain ⟨_,p,v⟩ := dimension t
  have hp := fun i => (atoms (w i)).property
  have r := FlatSAT.probes k p hp v
  have j := emit k p hp v (P:=fun i => piece (players (w i)).val (atoms (w i)).val)
    (pieceEmit (lift (size v) k) (lift (size v) p) (fun u => hp u.1) r)
  have e (n : Nat) (u : Word) : putHeader n (putHeader 1 u) =
      ATSPrintIndex.unary n ++ ([false,true,false] ++ u) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [putHeader,ih,ATSPrintIndex.unary,ATSPrintIndex.unary,List.replicate_succ]; rfl
  simp only [direct,e]
  exact append k (append (fixed _ _) (append (preambleEmit k p) j))

end ATL.Complexity.BlockWriter
