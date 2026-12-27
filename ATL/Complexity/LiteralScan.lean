import ATL.Complexity.LiteralLayout

/-! Obtain the commands by a left-to-right scan at the actual mask
width. No subtree index or parse tree is supplied to the printer. -/
namespace ATL.Complexity.LiteralMachine
open Encoding ATSPromise ATSPromise.Checked ATSPromise.Syntax ATSRetained.Family
variable {k : Nat} {X : Type} {C : Context X} {d : X → Nat} {w : X → Word}

open Classical in
noncomputable def piece (k : Nat) (w : Word) : Word :=
  if tagAt false false false w then copy name ++ close
  else if tagAt false false true w then copy arrow ++ push true
  else if tagAt false true false w then copy arrow ++ push false ++ copy arrow ++ push true
  else if tagAt true false true w then copy (w.take (3+k)) ++ push false
  else copy (w.take (3+k))

theorem scanned (f : InputFormula k 1) (r : Word) :
    (FlatSAT.windows f r).flatMap (piece k) = commands f := by
  induction f generalizing r <;>
    simp only [FlatSAT.windows,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
      List.append_nil,commands, *] <;>
    simp [piece,tagAt,putTree,BlockWriter.x,BlockWriter.g,BlockWriter.u,List.append_assoc,
      show 3+k=k+1+1+1 by omega,List.take_succ_cons]

theorem copyEmit (h : Emit C w) : Emit C (fun i => copy (w i)) := by
  unfold copy
  simp only [list_eq (w _) (fun b => [false,b])]
  apply enumerate (size h) (f:=fun i j => [false,(w i).get j])
  have e (i : X) (j : Fin (w i).length) : (w i).get j = ATSCell.bit (w i) j.val := by
    simp [ATSCell.bit]
  simp only [e]
  exact append (letter _ false) (ATSCell.bitRead (lift (size h) h) (index (size h)))

theorem pieceEmit (a : Num C d) (h : Emit C w) :
    Emit C (fun i => piece (d i) (w i)) := by
  have t := copyEmit (ATSCell.take (plus (constant C 3) a) h)
  exact Marker.chooseWord (FlatSAT.tagTest h false false false) (fixed _ _)
    (Marker.chooseWord (FlatSAT.tagTest h false false true) (fixed _ _)
      (Marker.chooseWord (FlatSAT.tagTest h false true false) (fixed _ _)
        (Marker.chooseWord (FlatSAT.tagTest h true false true) (append t (fixed _ _)) t)))

noncomputable def stream (w : Word) :=
  let k := (players w).val
  copy (prologue k) ++ BlockWriter.scan k 1 (FlatSAT.payloadOf w) (piece k)

theorem streamEmit (h : Emit C w) : Emit C (fun i => stream (w i)) := by
  obtain ⟨_,m,t⟩ := dimension h
  obtain ⟨_,_,u⟩ := dimension t
  have r := FlatSAT.probes m (constant _ 1) (fun _ => Nat.zero_lt_one) u
  exact append (copyEmit (BlockWriter.Primitive.headerEmit m (fixed C (putHeader 2 []))))
    (BlockWriter.emit m (constant _ 1) (fun _ => Nat.zero_lt_one) u
      (P:=fun i => piece (players (w i)).val) (pieceEmit (lift (size u) m) r))

theorem onTree (f : InputFormula k 1) (pos : 0 < k) :
    stream (encodeFormula ⟨k,1,f⟩) = copy (prologue k) ++ commands f := by
  have a := header ⟨k,pos⟩ (putHeader 1 (putTree f []))
  have b := header ⟨1,by decide⟩ (putTree f [])
  dsimp only [stream,encodeFormula,putFormula,players,FlatSAT.payloadOf]
  rw [a.2.1,a.2.2,b.2.2,BlockWriter.scan_eq,scanned]

end ATL.Complexity.LiteralMachine
