import ATL.Complexity.LiveProbe

/-! Emit all time-zero proposals at one address from a single shared input lookup. -/
namespace ATL.Complexity.SeedRows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop

variable {n a H k c j : Nat} {w : Word} {t : Tape}

def seed (D : Machine n a) (zero : Bool) (bit : Option Bool) : Cell n a :=
  ⟨match bit with | none => .blank | some b => .input b,
    if zero then some D.start else none⟩

theorem seed_eq (D : Machine n a) (w : Word) (i : Circular.Index H) :
    seed D (decide (i.val = 0)) w[i.val]? = (D.circle H w).seed i := by
  change _ = (⟨Machine.initialTape w i.val,if (i.val : Int) = 0 then some D.start else none⟩ :
    Cell n a)
  simp [seed,Machine.initialTape,show ¬ (i.val : Int) < 0 by omega]
  cases w[i.val]? <;> rfl

def hit (x : Cell n a) (q : Fin (cellCount n a)) := decide (x = (cells n a).decode q)

theorem hit_iff (x : Cell n a) (q : Fin (cellCount n a)) :
    hit x q = true ↔ q = (cells n a).encode x := by
  rw [hit,decide_eq_true_eq]
  constructor
  · intro e; rw [e,Numbering.encode_decode]
  · intro e; rw [e,Numbering.decode_encode]

/-- At every address exactly one of the proposed cells gives a Win row. -/
theorem unique_hit (x : Cell n a) :
    ∃ q, hit x q = true ∧ ∀ r, hit x r = true → r = q :=
  ⟨_,(hit_iff x _).mpr rfl,fun _ h => (hit_iff x _).mp h⟩

def one (n a k : Nat) (win : Bool) :=
  Control.branch (series LiveProbe.bit (FirstClaim.header n a))
    (fun _ => FirstClaim.program n a k win)

theorem one_run (win : Bool) (bank : Bank c k w t j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (one n a k win) t t true
      (FirstClaim.row n a (deadline k w.length) win) := by
  have send : Call (0 : Position w) (offset c 5 w) (FirstClaim.program n a k win) t t true
      (FirstClaim.targets n a (deadline k w.length) win) :=
    series_run _ _ _ (fun _ => SinkRows.index_at win bank cap)
  exact branch (fun _ => FirstClaim.program n a k win)
    (LiveProbe.fixed (FirstClaim.header n a) _) send

def emitCells (k : Nat) (x : Cell n a) :=
  series (fun q => one n a k (hit x q)) (List.finRange (cellCount n a))

def fields (H : Nat) (x : Cell n a) :=
  (List.finRange (cellCount n a)).flatMap fun q => FirstClaim.row n a H (hit x q)

theorem emit_run (x : Cell n a) (bank : Bank c k w t j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (emitCells k x) t t true
      (fields (deadline k w.length) x) :=
  series_run _ _ _ (fun q => one_run (hit x q) bank cap)

def program (D : Machine n a) (k : Nat) :=
  LiveProbe.inspect k (fun zero bit => emitCells k (seed D zero bit))

def bits (D : Machine n a) (w : Word) (i : Circular.Index H) :=
  fields H ((D.circle H w).seed i)

theorem run (D : Machine n a) (i : Circular.Index (deadline k w.length))
    (bank : Bank c k w t i.val)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (program D k) t t true (bits D w i) := by
  rw [bits,← seed_eq]
  exact LiveProbe.inspect_run (fun zero bit => emitCells k (seed D zero bit)) bank
    (emit_run _ bank cap)

theorem length (D : Machine n a) (w : Word) (i : Circular.Index H) :
    (bits D w i).length = cellCount n a * FirstClaim.size n a H := by
  unfold bits fields
  rw [RootBatch.length_fixed _ _ (FirstClaim.size n a H),List.length_finRange]
  intro q
  exact FirstClaim.row_length _

end ATL.Complexity.SeedRows
