import ATL.Complexity.BlockPrimitiveText

/-! No syntax conversion is free. Read the compact primitive input
and feed its Boolean expansion to the block writer through paid ports. -/
namespace ATL.Complexity.BlockWriter.Primitive
open Encoding ATL.Block.Paper ATSPromise ATSRetained.Family
variable {k p : Nat}
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}

theorem tokenEmit (a : Num C d) (v : Num C b) (hp : ∀ i, 0 < b i) (h : Emit C w) :
    Emit C (fun i => token (d i) (b i) (w i)) := by
  have r := (Destination.read v hp (FlatSAT.tailRead h)).2.1
  have l := ATSCell.take (plus (constant C 3) (Address.width v hp)) h
  have q := ATSCell.take (plus (constant C 3) a) h
  exact Marker.chooseWord (FlatSAT.tagTest h false false false)
    (Marker.chooseWord (FlatSAT.numEq r (constant C 0))
      (append (append (append (fixed C (Marker.negBits ++ Marker.orBits)) l) (fixed C Marker.negBits)) l) l)
    (Marker.chooseWord (FlatSAT.tagTest h false false true) (fixed C _)
      (Marker.chooseWord (FlatSAT.tagTest h false true false) (fixed C _) q))

theorem headerEmit (a : Num C d) (h : Emit C w) :
    Emit C (fun i => putHeader (d i) (w i)) := by
  have e (n : Nat) (v : Word) : putHeader n v = ATSPrintIndex.unary n ++ ([false] ++ v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [putHeader,ih,ATSPrintIndex.unary,ATSPrintIndex.unary,List.replicate_succ]; rfl
  simp only [e]
  exact append a (append (fixed C _) h)

open ATSPromise.Checked
noncomputable def prepare (w : Word) :=
  let k := (players w).val
  let p := (atoms w).val
  putHeader k (putHeader p (scan k p (FlatSAT.payloadOf w) (token k p)))

theorem prepareEmit (h : Emit C w) : Emit C (fun i => prepare (w i)) := by
  obtain ⟨_,k,t⟩ := dimension h
  obtain ⟨_,p,v⟩ := dimension t
  have hp := fun i => (atoms (w i)).property
  have r := FlatSAT.probes k p hp v
  exact headerEmit k (headerEmit p (emit k p hp v
    (P:=fun i => token (players (w i)).val (atoms (w i)).val)
    (tokenEmit (lift (size v) k) (lift (size v) p) (fun u => hp u.1) r)))

theorem prepared (f : InputFormula k p) (hk : 0 < k) :
    prepare (encodeFormula ⟨k,p,f⟩) = encodeFormula ⟨k,p,expand f⟩ := by
  have hp := FormulaInput.atoms_pos ⟨k,p,f⟩
  have a := header ⟨k,hk⟩ (putHeader p (putTree f []))
  have b := header ⟨p,hp⟩ (putTree f [])
  dsimp only [prepare,encodeFormula,putFormula,players,atoms,FlatSAT.payloadOf]
  rw [a.2.1,a.2.2,b.2.1,b.2.2,scan_eq,read]

open Classical in
noncomputable def convert (w : Word) :=
  if FlatSAT.shape w then direct (prepare w) else [false]

theorem timed : HardWriter.Timed convert := by
  have h : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
  obtain ⟨a,m,t⟩ := dimension h
  obtain ⟨b,n,v⟩ := dimension t
  have hp := fun i => (atoms i).property
  have shape : Test (source 0 0 0) FlatSAT.shape :=
    (Test.bit a).both ((Test.bit b).both (Syntax.tree m n hp v))
  have e : Emit (source 0 0 0) convert :=
    Marker.chooseWord shape (directEmit (prepareEmit h)) (fixed _ _)
  apply Implicit.Projection.port ((source_iff 0 0 0 _).mp e)
  rw [convert,if_neg (show ¬FlatSAT.shape [] from fun h => Bool.false_ne_true h.1)]
  decide

theorem onTree (f : InputFormula k p) (hk : 0 < k) :
    convert (encodeFormula ⟨k,p,f⟩) = encodeFormula ⟨k,1,Block.Input.out (expand f)⟩ := by
  rw [convert,if_pos (FlatSAT.framed _ hk),prepared f hk,exactCode _ hk]

end ATL.Complexity.BlockWriter.Primitive
