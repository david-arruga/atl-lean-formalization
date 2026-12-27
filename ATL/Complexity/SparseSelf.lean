import ATL.Complexity.SparseComplete

/-! A self-map of the sparse binary representation. Only a
syntactically valid primitive tree can trigger the formula branch.
Malformed words and words for another player count remain outside
the target language. -/
namespace ATL.Complexity.Sparse
open Encoding ATSPromise ATSRetained.Family SingleArena Block.Paper
variable {k : Nat}

theorem alternative (w : Word) : total w = [false] ∨
    ∃ r, 0 < r ∧ ∃ g : Expr (Fin r) (Fin 1),
      total w = BlockWriter.Primitive.inputWord g ∧ ¬ SingleLiteral.closed g := by
  unfold total writer SingleLiteral.translate
  split
  · let v := BlockWriter.Primitive.total (compress w)
    by_cases h : LiteralMachine.ready v
    · obtain ⟨r,pos,f,e⟩ := LiteralMachine.packed h
      right
      refine ⟨r,pos,raise f.decode,?_,SingleLiteral.occurs _⟩
      change LiteralMachine.writer v = _
      rw [e,LiteralMachine.exact _ pos]
    · exact .inl (LiteralMachine.reject h)
  · exact .inl rfl

noncomputable def translate (w : Word) :=
  if total w = [false] then [false] else printOne (total w)

theorem translateTimed : HardWriter.Timed translate := by
  have g : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
  have x := StackPort.output g totalTimed
  have a : ArrayOf (source 0 0 0) id (fun _ => []) := fixed _ []
  have e : Emit (source 0 0 0) translate := by
    have q := Marker.chooseWord (Guess.eqTest x (fixed _ [false])) (fixed _ [false])
      (reconstructEmit a x)
    simpa only [show translate = (fun w => if total w = [false] then [false]
      else reconstruct [] (total w)) from rfl, id_eq] using q
  apply Implicit.Projection.port ((source_iff 0 0 0 _).mp e)
  unfold translate
  split
  · decide
  · intro z
    have h := congrArg List.length z
    rw [printOne,reconstruct,putHeader_length,List.length_nil] at h
    omega

theorem playerCount (pos : 0 < k) {w : Word} {s : Bool} (h : single s pos w) :
    Count.amount w = k := by
  obtain ⟨g,rfl,_⟩ := h
  exact (Count.fields (readHeader_putHeader ..)).1

theorem playerTree (pos : 0 < k) {w : Word} (h : SingleLiteral.language true pos w) :
    Count.amount w = k := by
  obtain ⟨g,rfl,_⟩ := h
  exact (Count.fields (readHeader_putHeader ..)).1

theorem output (pos : 0 < k) {w : Word} {g : Expr (Fin k) (Fin 1)}
    (e : total w = BlockWriter.Primitive.inputWord g) : translate w = inputWord (firstName g) := by
  have a : Count.amount (BlockWriter.Primitive.inputWord g) = k :=
    (Count.fields (readHeader_putHeader ..)).1
  have b : BlockWriter.Primitive.inputWord g ≠ [false] := by
    intro z
    rw [z] at a
    change 0 = k at a
    omega
  rw [translate,e,if_neg b,printedWord pos]

theorem selfCorrect (s : Bool) (pos : 0 < k) (w : Word) :
    single s pos (translate w) ↔ language pos w := by
  rw [← allWords true pos]
  rcases alternative w with bad|⟨r,hr,g,e,occ⟩
  · rw [translate,bad,if_pos rfl]
    constructor
    · intro h
      have z := playerCount pos h
      change 0 = k at z
      omega
    · intro h
      have z := playerTree pos h
      change 0 = k at z
      omega
  · rw [output hr e,e]
    by_cases b : r = k
    · subst r
      rw [oneTree s pos occ,SingleLiteral.onTree,and_iff_right (fun _ => occ)]
    · constructor
      · intro h
        have z := playerCount pos h
        exact (b (((Count.fields (readHeader_putHeader ..)).1.symm).trans z)).elim
      · exact fun h => (SingleLiteral.wrong pos (wire g) (.inl b) h).elim

theorem selfReduction (s : Bool) (pos : 0 < k) :
    HardWriter.Reduces (language pos) (single s pos) :=
  ⟨_,translateTimed,selfCorrect s pos⟩

end ATL.Complexity.Sparse
