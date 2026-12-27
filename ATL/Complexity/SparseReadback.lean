import ATL.Complexity.SparseRecovery

/-! A bounded selection with a default empty packet. Regeneration
scans compact input only at the certified width, even on a failed
comparison with the sparse word. -/
namespace ATL.Complexity.Sparse
open Encoding ATSPromise ATSPromise.Checked ATSRetained.Family
variable {X : Type} {C : Context X} {xs : X → List Word} {d b j : X → Nat} {w : X → Word}

def select (ys : List Word) (n : Nat) (i : Fin ys.length) :=
  if i.val = n then ys.get i else []

theorem selection (ys : List Word) (n : Nat) :
    (List.finRange ys.length).flatMap (select ys n) = fetch ys n := by
  induction ys generalizing n with
  | nil => simp [fetch]
  | cons u ys ih =>
    change (List.finRange (ys.length+1)).flatMap (select (u::ys) n) = _
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    cases n with
    | zero => simp [select,fetch]
    | succ n => simpa [select,fetch,show select ys n = (fun i : Fin ys.length => if i.val = n then ys.get i else []) from rfl] using ih n

theorem chooseNat {u : X → Word} (a : Num C d) (r : Num C j) (h : Emit C w) (g : Emit C u) :
    Emit C (fun x => if d x = j x then w x else u x) := by
  simpa only [beq_iff_eq] using branch (equal a r) h g

theorem fetchEmit (h : ArrayOf C id xs) (i : Num C j) :
    Emit C (fun x => fetch (xs x) (j x)) := by
  have n := ATSRetained.Family.length h
  simp only [← selection]
  apply enumerate n (f:=fun x => select (xs x) (j x))
  exact chooseNat (index n) (lift n i) (current (xs:=xs) (code:=id) h)
    (fixed _ [])

theorem pieceEmit (h : ArrayOf C id xs) (a : Num C d) (v : Num C b)
    (hp : ∀ i, 0 < b i) (g : Emit C w) :
    Emit C (fun i => piece (xs i) (d i) (b i) (w i)) := by
  have r := (Destination.read v hp (FlatSAT.tailRead g)).2.1
  have z := fetchEmit h (sub r (constant C 1))
  have rest := ATSCell.cut (constant C 1) z
  simp only [List.drop_one] at rest
  have q := ATSCell.take (plus (constant C 3) a) g
  exact Marker.chooseWord (FlatSAT.tagTest g false false false)
    (chooseNat r (constant C 0) (fixed _ _)
      (frame (append (letter C true) rest)))
    (Marker.chooseWord (FlatSAT.tagTest g false true false) (fixed _ _)
      (frame (append (letter C false) q)))

theorem scanEmit (h : ArrayOf C id xs) (m : Num C d) (n : Num C b)
    (hp : ∀ i, 0 < b i) (u : Emit C w) :
    Emit C (fun i => BlockWriter.scan (d i) (b i) (w i) (piece (xs i) (d i) (b i))) := by
  have r := FlatSAT.probes m n hp u
  let l := ATSRetained.Family.size u
  exact BlockWriter.emit m n hp u (P:=fun i => piece (xs i) (d i) (b i))
    (pieceEmit (C:=extend l) (xs:=fun z => xs z.1) (lift l h) (lift l m)
      (lift l n) (fun z => hp z.1) r)

theorem reconstructEmit (h : ArrayOf C id xs) (g : Emit C w) :
    Emit C (fun i => reconstruct (xs i) (w i)) := by
  obtain ⟨_,m,t⟩ := dimension g
  obtain ⟨_,n,u⟩ := dimension t
  exact BlockWriter.Primitive.headerEmit m (scanEmit h m n (fun i => (atoms (w i)).property) u)

theorem checkEmit (h : Emit C w) : Emit C (fun i => checkBack (w i)) :=
  reconstructEmit (xs:=fun i => records (Count.rest (w i))) (w:=fun i => compress (w i))
    (extract (Count.read h).2.2.2) (compressEmit h)

end ATL.Complexity.Sparse
