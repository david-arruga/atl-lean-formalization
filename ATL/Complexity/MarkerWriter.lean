import ATL.Complexity.MarkerChunks

/-! The leaf code uses unary enumeration after decoding, so the signature header pays for every repetition. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}

theorem leafEmit (a : Num C d) : Emit C (fun i => leaf (d i)) := by
  have t := plus a (constant C 1)
  have e := enumerate t (f:=fun _ _ => tick) (fixed _ _)
  exact append (append (fixed _ _) e) (fixed _ _)

open Classical in
theorem chooseWord {P : X → Prop} (h : Test C P) {u v : X → Word} (a : Emit C u) (b : Emit C v) :
    Emit C (fun i => if P i then u i else v i) := by
  obtain ⟨f,g,t⟩ := h
  have e := branch g a b
  simpa only [t] using e

theorem chunkEmit (a : Num C d) (hp : ∀ i, 0 < d i) (g : Emit C w) :
    Emit C (fun i => chunk (d i) (w i)) := by
  have r := (Destination.read a hp (FlatSAT.tailRead g)).2.1
  exact chooseWord (FlatSAT.tagTest g false false false) (leafEmit r)
    (chooseWord (FlatSAT.tagTest g false false true) (fixed _ _)
    (chooseWord (FlatSAT.tagTest g false true false) (fixed _ _)
    (chooseWord (FlatSAT.tagTest g false true true) (fixed _ _) (fixed _ _))))

end ATL.Complexity.Marker
