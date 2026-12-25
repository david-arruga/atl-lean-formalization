import ATL.Complexity.SerialStream

/-! Exact output words, including both headers and both occurrences
of the singleton marker. Each reread starts at the input left end. -/
namespace ATL.Complexity.Serial
open Encoding FixedMask HardFragment HardLogic SerialMaps HardDeadline
variable {r x y : Word} {B p : Nat}

def writeWide (k : Nat) :=
  seq (literal (putHeader k [])) (seq (seq .reset (introPass true)) (.loop (stream true k)))

def mark := seq (literal [false,true,true,true])
  (seq (seq .reset (introPass false)) (.loop (stream false 1)))

def padding := seq (literal (orBits ++ negBits ++ orBits)) (seq mark (seq (literal negBits) mark))
def writeTight :=
  seq (literal (putHeader 1 [])) (seq (seq .reset (introPass true))
    (seq padding (seq (seq .reset (introPass false)) (.loop (stream true 1)))))

theorem begin_run (d : Bool) (f : F p) :
    Run (SerialHardness.code f) B (seq .reset (introPass d)) (base r x y)
      (base (putTree f.toInput []) x y) true (out d (putHeader p [])) :=
  thenRun .reset (intro_run d p)

theorem wide_run (k : Nat) (f : F p) (ok : Small f) (sz : x.length = indexWidth p)
    (le : x.length ≤ B) :
    Run (SerialHardness.code f) B (writeWide k) (base r x y)
      (base [] x y) false (wide k f) := by
  have g := thenRun (literal_run (r := r) (y := y) (putHeader k []))
    (thenRun (begin_run true f) (stream_all (k := k) f ok sz le))
  simpa only [writeWide,out,if_true,wide,encodeFormula,putFormula,← putHeader_append,
    List.nil_append] using g

theorem mark_run (f : F p) (ok : Small f) (sz : x.length = indexWidth p) (le : x.length ≤ B) :
    ∃ t, Run (SerialHardness.code f) B mark (base r x y)
      (base t x y) false (TightPad.modal f.toInput.decode.baseAtom) := by
  obtain ⟨t,g⟩ := stream_first (w := SerialHardness.code f) (r := []) (y := y) f ok sz le
  exact ⟨t,thenRun (literal_run _) (thenRun (begin_run false f) g)⟩

theorem prefix_run (f : F p) (ok : Small f) (sz : x.length = indexWidth p) (le : x.length ≤ B) :
    ∃ t, Run (SerialHardness.code f) B padding (base r x y)
      (base t x y) false (TightPad.bits f.toInput.decode.baseAtom) := by
  obtain ⟨t,a⟩ := mark_run (y := y) (r := r) f ok sz le
  obtain ⟨u,b⟩ := mark_run (y := y) (r := t) f ok sz le
  have g := thenRun (literal_run (orBits ++ negBits ++ orBits))
    (thenRun a (thenRun (literal_run negBits) b))
  exact ⟨u,by simpa only [padding,TightPad.bits,List.append_assoc] using g⟩

theorem tight_run (f : F p) (ok : Small f) (sz : x.length = indexWidth p) (le : x.length ≤ B) :
    Run (SerialHardness.code f) B writeTight (base r x y)
      (base [] x y) false (padded f) := by
  obtain ⟨t,a⟩ := prefix_run (r := putTree f.toInput []) (y := y) f ok sz le
  have g := thenRun (literal_run (r := r) (putHeader 1 [])) (thenRun (begin_run true f)
    (thenRun a (thenRun (begin_run false f) (stream_all (k := 1) f ok sz le))))
  simpa only [writeTight,out,if_true,Bool.false_eq_true,if_false,padded,encodeFormula,
    putFormula,TightPad.split,← putHeader_append,List.nil_append] using g

end ATL.Complexity.Serial
