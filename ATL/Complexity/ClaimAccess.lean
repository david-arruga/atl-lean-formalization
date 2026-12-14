import ATL.Complexity.ClaimSpace
import ATL.Complexity.ClaimStream

/-! After computing the horizon from the length, a row uses at most one
input symbol. Only time-zero cell tests can request one. -/
namespace ATL.Complexity.ClaimGame.Stream
open Encoding Circular

variable {n a H : Nat} (M : Machine n a)

def request : Node n a H → Option Nat
  | .claim ⟨0,_⟩ i _ => some i.val
  | _ => none

/-- All other seed positions may use dummy data since this row cannot
inspect them. The initial head is at cell zero even on the empty word. -/
def localBoard (H : Nat) (bit : Option Bool) : Board n a H where
  left := Circular.left
  right := Circular.right
  seed i := ⟨match bit with | none => .blank | some b => .input b,
    if i.val = 0 then some M.start else none⟩

def probe (w : Word) (s : Node n a H) : Option Bool :=
  (request s).bind fun j => w[j]?

theorem step_probe (w : Word) (s : Node n a H) (v : Choice s) :
    step M (localBoard M H (probe w s)) s v = step M (M.circle H w) s v := by
  cases s with
  | root => obtain ⟨_,_,_⟩ := v; rfl
  | claim t i x =>
    obtain ⟨_|t,h⟩ := t
    · have eq : (localBoard M H (probe w (.claim (0 : Fin (H+1)) i x))).seed i =
          (M.circle H w).seed i := by
        change (localBoard M H w[i.val]?).seed i = _
        simp [localBoard, Machine.circle, Machine.initial, Config.row, Machine.initialTape, show ¬ (i.val : Int) < 0 by omega]
        cases w[i.val]? <;> rfl
      rw [step,step]
      rw [show (localBoard M H (probe w (.claim ⟨0,h⟩ i x))).seed i = _ from eq]
    · rfl
  | challenge t i xyz => cases (show Branch from v) <;> rfl
  | win | lose => rfl

theorem target_probe (w : Word) (s : Node n a H) (u : Fin (ownerCount s)) :
    target M (localBoard M H (probe w s)) s u = target M (M.circle H w) s u := by
  unfold target
  rw [step_probe]

variable {σ : Type} (emit : σ → Bool → σ)

def singleReadRow (w : Word) (z : σ) (j : StateId n a H) : σ :=
  let b := probe w ((states n a H).decode j)
  row emit M (localBoard M H b) z j

theorem singleReadRow_eq (w : Word) :
    singleReadRow (H := H) M emit w = row emit M (M.circle H w) := by
  funext z j
  simp only [singleReadRow,row,target_probe]

/-- Length-dependent headers, one optional lookup per state, fixed suffix. -/
def stream (k : Nat) (w : Word) (z : σ) : σ :=
  let H := horizon (bits w.length ((w.length+2)^k))
  frame emit (singleReadRow (H := H) M emit w) z

theorem stream_eq (k : Nat) (w : Word) (z : σ) :
    stream M emit k w z = (encodeGame (instanceAt M k w)).foldl emit z := by
  simp only [stream,singleReadRow_eq]
  exact write_eq ..

/-- Observation of the emitted bits in order. Only this test consumer
accumulates the entire output. -/
def streamedWord (k : Nat) (w : Word) : Word :=
  (stream M (fun l b => b :: l) k w []).reverse

theorem streamedWord_eq (k : Nat) (w : Word) :
    streamedWord M k w = encodeGame (instanceAt M k w) := by
  rw [streamedWord,stream_eq]
  simp

theorem hard_of_streamed_writer
    (writer : ∀ {r b : Nat} (D : Machine r b) (k : Nat), LogSpaceMap (streamedWord D k)) :
    PHard FixedLanguage ∧ PHard (fun w => modelCheck w = true) := by
  apply hard_of_writer
  intro r b D k
  rw [← show streamedWord D k = _ from funext (streamedWord_eq D k)]
  exact writer D k

end ATL.Complexity.ClaimGame.Stream
