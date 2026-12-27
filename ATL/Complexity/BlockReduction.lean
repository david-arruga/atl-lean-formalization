import ATL.Complexity.BlockEmit
import ATL.Complexity.MarkerDecision

/-! A single uniform transducer for full ATL. On every positive
signature it preserves the player count and replaces the alphabet
by a singleton. Invalid inputs are sent to a malformed word. -/
namespace ATL.Complexity.BlockWriter
open Encoding ATL.Block ATSPromise ATSRetained.Family Marker.Single
variable {k p : Nat}

open Classical in
noncomputable def writer (w : Word) :=
  if FlatSAT.shape w then direct w else [false]

theorem writes {X : Type} {C : Context X} {w : X → Word} (h : Emit C w) :
    Emit C (fun i => writer (w i)) := by
  obtain ⟨a,m,t⟩ := Checked.dimension h
  obtain ⟨b,n,v⟩ := Checked.dimension t
  have hp := fun i => (Checked.atoms (w i)).property
  have shape : Test C (fun i => FlatSAT.shape (w i)) :=
    (Test.bit a).both ((Test.bit b).both (Syntax.tree m n hp v))
  exact Marker.chooseWord shape (directEmit h) (fixed _ _)

theorem reject {w : Word} (b : ¬ FlatSAT.shape w) : writer w = [false] := by
  rw [writer,if_neg b]

theorem timed : HardWriter.Timed writer := by
  have h : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
  apply Implicit.Projection.port ((source_iff 0 0 0 _).mp (writes h))
  change writer [] ≠ []
  rw [reject (w:=[]) (fun s => Bool.false_ne_true s.1)]
  decide

theorem onTree (f : InputFormula k p) (pos : 0 < k) :
    writer (encodeFormula ⟨k,p,f⟩) = encodeFormula ⟨k,1,Input.out f⟩ := by
  rw [writer,if_pos (FlatSAT.framed _ pos),exactCode f pos]

theorem canonical (x : FormulaInput) :
    SATInput.language (encodeFormula x) ↔ FiniteSatisfiable x.tree.decode := by
  refine ⟨?_,fun h => ⟨x,rfl,h⟩⟩
  rintro ⟨y,e,h⟩
  have a := congrArg decodeFormula e
  rw [decodeFormula_encode,decodeFormula_encode] at a
  exact (Option.some.inj a).symm ▸ h

theorem fixed_iff (r : Nat) (w : Word) :
    language r (writer w) ↔ FixedDecision.language r w := by
  rw [FixedDecision.language,FixedReject.guard]
  by_cases b : FlatSAT.shape w
  · obtain ⟨f,_,eq⟩ := FlatSAT.parse w b
    have pos := (Checked.players w).property
    rw [eq,onTree f pos,Marker.Single.language,headers,canonical,FixedReject.header,canonical]
    simp only [Input.correct,and_true]
  · rw [reject b]
    constructor
    · rintro ⟨⟨v,e⟩,_⟩
      cases r <;> simp [putHeader] at e
    · rintro ⟨_,x,rfl,h⟩
      obtain ⟨_,M,_,_⟩ := h
      exact (b (FlatSAT.framed x M.players_pos)).elim

theorem reduction (r : Nat) :
    HardWriter.Reduces (FixedDecision.language r) (language r) :=
  ⟨writer,timed,fixed_iff r⟩

theorem supplied : HardWriter.Reduces SATInput.language (fun w => ∃ r, language r w) := by
  refine ⟨writer,timed,fun w => ?_⟩
  simp only [fixed_iff,FixedDecision.language,FixedReject.guard]
  constructor
  · rintro ⟨_,_,h⟩; exact h
  · rintro ⟨x,rfl,h⟩
    exact ⟨x.players,(FixedReject.header ..).mpr rfl,x,rfl,h⟩

end ATL.Complexity.BlockWriter
