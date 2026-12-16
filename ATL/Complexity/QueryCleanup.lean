import ATL.Complexity.StripErase

/-! The returned tape retains only the original data and boundary markers.
A false mask bit or false reply still counts as occupied. -/
namespace ATL.Complexity.QueryCleanup
open DecisionLink TrackProduct QueryView QueryTransport MenuCarry Encoding WindowAddress
  ResponseShift

def rule : StripErase.Rule width where
  stop z := (read 864 3 z).2 == stopCell
  used z := let p := read 864 3 z
            p.2 != .blank || (FieldCell.read p.1).1.out.isSome
  clear z := pack (writeOut (read 864 3 z).1 none) (.blank : Symbol 3)

variable (x : GameInput) (s : Fin x.states.val) (c : Vector Bool x.players.val)
  (r : RegionPass.Report x.states.val)
local notation "A" => (WordAddress.start x s : Int)
local notation "L" => WindowAddress.base x s
local notation "H" => GameQuery.hits x s r
local notation "V" => streamOutput x s r
local notation "U" => joined x s c r false
local notation "K" => x.players.val

def length := max K (List.length (H))

theorem mark (j : Int) (h : A < j) :
    marks x s c false j = Machine.initialTape c.toList.reverse (j-A-1) := by
  have l : L < A := by unfold WindowAddress.base; omega
  simp [marks,MenuWindow.layout,show j ≠ L by omega,show j ≠ A by omega,
    show ¬ j < A by omega]

theorem used (j : Int) (h : A < j) :
    rule.used (U j) = true ↔ j ≤ A + length x s r := by
  simp only [rule,joined,tape,unpack,mark x s c j h,Machine.initialTape,
    if_neg (by omega : ¬ j-A-1 < 0)]
  have l : c.toList.reverse.length = K := by simp
  by_cases k : j ≤ A+K
  · rw [List.getElem?_eq_getElem (by omega),iff_true_intro (by unfold length; omega :
        j ≤ A + length x s r)]
    simp
  rw [List.getElem?_eq_none (by omega)]
  by_cases b : j ≤ A+(H).length
  · have e := stream_bit x s r (j-A-1).toNat (by omega)
    rw [show A+(↑(j-A-1).toNat : Int)+1 = j by omega] at e
    simp [e,length]; omega
  have e : (FieldCell.read (V j)).1.out = none :=
    outside (GameStream.row true x s) H _ j (.inr (by change A+(H).length+1 ≤ j; omega))
  simp [e,length]; omega

def emptyMarks := MenuWindow.layout L A [] false
def bare := FieldCell.tape
  (fun j => ⟨tag (GameStream.row true x s) j,none,none⟩) (HitField.source (encodeGame x) r)
def result := tape (bare x s r) (emptyMarks x s)

theorem clear (j : Int) (h : A < j) : rule.clear (U j) = result x s r j := by
  have l : L < A := by unfold WindowAddress.base; omega
  simp [rule,joined,tape,unpack,writeOut,streamOutput,output,FieldCell.tape,FieldCell.unpack,
    stage,result,bare,emptyMarks,MenuWindow.layout,show j ≠ L by omega,show j ≠ A by omega,
    show ¬ j < A by omega,Machine.initialTape]

theorem stable (j : Int) (h : j ≤ A ∨ A+length x s r < j) : U j = result x s r j := by
  have m : marks x s c false j = emptyMarks x s j := by
    have le : j ≤ A ∨ A+K < j := by unfold length at h; omega
    unfold marks emptyMarks MenuWindow.layout
    have p : Machine.initialTape (a := 3) c.toList.reverse (j-A-1) =
        Machine.initialTape [] (j-A-1) := by
      unfold Machine.initialTape
      split
      · rfl
      rw [List.getElem?_eq_none (by simp; omega),List.getElem?_nil]
    rw [p]
  have z : (FieldCell.read (V j)).1.out = none := by
    by_cases q : j = A
    · subst j
      simp [streamOutput,output,FieldCell.tape,FieldCell.unpack,stage,GameStream.row]
    exact outside (GameStream.row true x s) H _ j (by
      change j < A ∨ A+(H).length+1 ≤ j
      unfold length at h; omega)
  simp only [streamOutput,output,FieldCell.tape,FieldCell.unpack] at z
  simp only [joined,tape,result,m,streamOutput,output,FieldCell.tape,bare]
  congr 2
  simp only [stage] at z ⊢
  rw [z]

theorem call :
    Call (StripErase.machine rule) A U (2*length x s r+3) true A (result x s r) := by
  have e : StripErase.stage rule U A = result x s r := by
    funext j
    rw [StripErase.stage]
    split
    · exact clear x s c r j (by assumption)
    · exact stable x s c r j (.inl (by omega))
  rw [← e]
  apply StripErase.call
  · have l : L < A := by unfold WindowAddress.base; omega
    simp [rule,joined,tape,unpack,marks,MenuWindow.layout,show A ≠ L by omega]
  · intro j h _
    simp only [rule,joined,tape,unpack,mark x s c j h,Machine.initialTape]
    split
    · rfl
    cases c.toList.reverse[(j-A-1).toNat]? <;> rfl
  · intro j h u
    exact (used x s c r j h).mpr u
  · have p := used x s c r (A+length x s r+1) (by omega)
    cases g : rule.used (U (A+length x s r+1)) with
    | false => rfl
    | true => have := p.mp g; omega
  · intro j h
    exact (clear x s c r j (by omega)).trans (stable x s c r j (.inr h)).symm

end ATL.Complexity.QueryCleanup
