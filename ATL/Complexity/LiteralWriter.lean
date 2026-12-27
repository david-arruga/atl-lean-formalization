import ATL.Complexity.LiteralScan

/-! A total binary map. Malformed input, a nonpositive player count
or an alphabet other than a singleton selects a short program printing
an invalid word. No property of a malformed command stream is assumed. -/
namespace ATL.Complexity.LiteralMachine
open Encoding ATSPromise ATSPromise.Checked ATSRetained.Family
open BlockWriter.Primitive Block.Paper
variable {k : Nat} {X : Type} {C : Context X} {w : X → Word}

def ready (v : Word) := FlatSAT.shape v ∧ (atoms v).val = 1

theorem packed {v : Word} (h : ready v) :
    ∃ r, 0 < r ∧ ∃ f : InputFormula r 1, v = encodeFormula ⟨r,1,f⟩ := by
  obtain ⟨f,_,e⟩ := FlatSAT.parse v h.1
  refine ⟨_,(players v).property,?_⟩
  have aux {a b : Nat} (x : InputFormula a b) (u : b = 1) :
      ∃ g : InputFormula a 1, encodeFormula ⟨a,b,x⟩ = encodeFormula ⟨a,1,g⟩ := by
    subst b
    exact ⟨x,rfl⟩
  obtain ⟨g,d⟩ := aux f h.2
  exact ⟨g,e.trans d⟩

theorem readyTree (f : InputFormula k 1) (pos : 0 < k) : ready (encodeFormula ⟨k,1,f⟩) := by
  have a := header ⟨k,pos⟩ (putHeader 1 (putTree f []))
  have b := header ⟨1,by decide⟩ (putTree f [])
  refine ⟨FlatSAT.framed _ pos,?_⟩
  dsimp only [atoms,encodeFormula,putFormula]
  rw [a.2.2,b.2.1]

open Classical in
noncomputable def safe (v : Word) :=
  if ready v then stream v else copy [false] ++ close

def result (x : Word) :=
  ((program.runFrom (atState 0 x [] []) (3*x.length+1)).stacks (some true)).reverse

theorem Renders.result_eq {x y : Word} (h : Renders x y) : result x = y := by
  rw [result,program.stable h.done (b:=true) rfl (Nat.le_refl _)]
  exact List.reverse_reverse _

noncomputable def writer (v : Word) := result (safe v)

theorem exact (f : InputFormula k 1) (pos : 0 < k) :
    writer (encodeFormula ⟨k,1,f⟩) = inputWord (raise f.decode) := by
  rw [writer,safe,if_pos (readyTree f pos),onTree _ pos]
  exact (whole f).result_eq

theorem reject {v : Word} (h : ¬ready v) : writer v = [false] := by
  rw [writer,safe,if_neg h]
  exact (terminal.prepend [false]).result_eq

theorem execute (v : Word) : Renders (safe v) (writer v) := by
  by_cases h : ready v
  · obtain ⟨r,pos,f,rfl⟩ := packed h
    rw [exact f pos,safe,if_pos h,onTree f pos]
    exact whole f
  · rw [reject h,safe,if_neg h]
    exact terminal.prepend [false]

theorem emit (h : Emit C w) : Emit C (fun i => writer (w i)) := by
  obtain ⟨a,m,t⟩ := dimension h
  obtain ⟨b,n,v⟩ := dimension t
  have hp := fun i => (atoms (w i)).property
  have shape : Test C (fun i => FlatSAT.shape (w i)) :=
    (Test.bit a).both ((Test.bit b).both (Syntax.tree m n hp v))
  have test : Test C (fun i => ready (w i)) := shape.both (FlatSAT.numEq n (constant C 1))
  have stream : Emit C (fun i => safe (w i)) :=
    Marker.chooseWord test (streamEmit h) (fixed _ _)
  exact render stream (fun i => execute (w i))

theorem timed : HardWriter.Timed writer := by
  have h : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
  apply Implicit.Projection.port ((source_iff 0 0 0 _).mp (emit h))
  change writer [] ≠ []
  rw [reject (v:=[]) (fun s => Bool.false_ne_true s.1.1)]
  decide

end ATL.Complexity.LiteralMachine
