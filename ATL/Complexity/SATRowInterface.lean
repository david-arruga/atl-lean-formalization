import ATL.Complexity.SATCompileRows

/-! The table retains the original input. Functional expansion reads
only the tape and the word length. A continuation must pay for its
own access to rows, source bits and all subsequent computations. -/
namespace ATL.Complexity.SATRowInterface
open Encoding SATStamp SATLayout SATReadRows SATCompileRows DecisionLink DecisionSeq

def classifiedTape (v : Tape size) : Tape SATFlags.space :=
  fun i => (inputView.get (exchange (v i))).2

theorem restore (x : FormulaInput) : classifiedTape (output x) = SATDistinct.output x := by
  funext i
  simp only [classifiedTape,output,physical,twice,SATMarkSweep.output,board,view,
    TrackProduct.joinTape,TrackProduct.plain,inputView,TrackProduct.unpack]
  rfl

def expand (v : Tape size) (n : Nat) : List Word :=
  let w := SATReadback.bits (SATRepresentatives.original (classifiedTape v)) n
  match readHeader w with
  | none => []
  | some (k,r) =>
    match readHeader r with
    | none => []
    | some (p,_) => (recover v n).map fun e =>
        SATVirtual.render k (SATIntervals.slice k p w e.addr) e.kind

theorem expands (x : FormulaInput) : expand (output x) (encodeFormula x).length =
    (TypeElimination.closure x.tree).map SATIntervals.payload := by
  rw [expand,restore,SATRepresentatives.restore,SATReadback.original]
  simp only [encodeFormula,putFormula,readHeader_putHeader]
  exact SATReadRows.closure x

def Solves {n : Nat} (N : Machine n size) (T : Nat → Nat) : Prop :=
  ∀ x : FormulaInput, 0 < x.players →
    ∃ t ≤ T (encodeFormula x).length, ∃ l v, Call N (-3) (output x) t x.sat l v

theorem compose {n : Nat} {N : Machine n size} {T : Nat → Nat} (h : Solves N T) :
    (follow machine N).DecidesWithin SATInput.language (fun b => 2112*(b+5)^7 + T b) := by
  intro w
  obtain ⟨t,le,l,v,path,post⟩ := SATCompileRows.run w
  have cap := Nat.le_trans le (bound _)
  suffices ∃ d ≤ 2112*(w.length+5)^7 + T w.length,
      (follow machine N).FirstHalt w d (suppliedSAT w) by
    obtain ⟨d,time,halt⟩ := this
    exact ⟨d,time,_,halt,suppliedSAT_iff w⟩
  cases e : SATInput.parse w with
  | none =>
    rw [e] at path
    rw [SATInput.rejected e]
    exact ⟨t,Nat.le_trans cap (Nat.le_add_right ..),(initial (fail N path)).1⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x e
    rw [e] at path
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp e
    obtain ⟨u,hu,_,_,tail⟩ := h x pos
    rw [suppliedSAT,onFormula_encode]
    exact ⟨_,Nat.add_le_add cap hu,(initial (pass path tail)).1⟩

end ATL.Complexity.SATRowInterface
