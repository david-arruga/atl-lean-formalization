import ATL.Complexity.SerialPrint

/-! One mode copies an entire checked prefix tree, changing the width
of empty masks. The other skips to the first leaf and copies it once. -/
namespace ATL.Complexity.Serial
open Encoding FixedMask HardFragment HardLogic

def tag (all : Bool) (v : Word) := literal (out all v)
def mask (k : Nat) := (Vector.replicate k false).toList
def modalTag (all : Bool) (k : Nat) (v : Word) :=
  seq (eat false) (tag all (v ++ mask k))

def stream (all : Bool) (k : Nat) :=
  bit (bit (bit (seq (literal [false,false,false]) (seq field (pass all)))
          (tag all [false,false,true]))
       (bit (tag all [false,true,false]) (modalTag all k [false,true,true])))
    (bit (bit (modalTag all k [true,false,false]) stop) stop)

variable {w r x y t v : Word} {B p k : Nat} {d : Bool}

theorem atom_step (i : Fin p) (sz : x.length = indexWidth p) (le : x.length ≤ B) :
    Run w B (stream d k) (base (putTree (InputFormula.atom (k := 1) i) r) x y)
      (base r x y) d (putTree (InputFormula.atom (k := k) i) []) := by
    have h := thenRun (field_run (w := w) (r := r) (y := y) i sz le) (skip (Nat.zero_le _) d)
    rw [List.append_nil] at h
    exact bit_cons (a := false) (bit_cons (a := false) (bit_cons (a := false)
      (thenRun (literal_run _) h)))

theorem neg_step : Run w B (stream d k) (base (false :: false :: true :: r) x y)
    (base r x y) true (out d [false,false,true]) :=
  bit_cons (a := false) (bit_cons (a := false) (bit_cons (a := true) (literal_run _)))

theorem or_step : Run w B (stream d k) (base (false :: true :: false :: r) x y)
    (base r x y) true (out d [false,true,false]) :=
  bit_cons (a := false) (bit_cons (a := true) (bit_cons (a := false) (literal_run _)))

theorem modal_step (v : Word) : Run w B (modalTag d k v) (base (false :: r) x y)
    (base r x y) true (out d (v ++ mask k)) :=
  thenRun (eat_run false false (r := r) (Nat.zero_le _) rfl) (literal_run _)

theorem next_step : Run w B (stream d k) (base (false :: true :: true :: false :: r) x y)
    (base r x y) true (out d ([false,true,true] ++ mask k)) :=
  bit_cons (a := false) (bit_cons (a := true) (bit_cons (a := true) (modal_step _)))

theorem always_step : Run w B (stream d k) (base (true :: false :: false :: false :: r) x y)
    (base r x y) true (out d ([true,false,false] ++ mask k)) :=
  bit_cons (a := true) (bit_cons (a := false) (bit_cons (a := false) (modal_step _)))

theorem stream_tree (f : F p) (ok : Small f) (sz : x.length = indexWidth p) (le : x.length ≤ B)
    (tail : Run w B (.loop (stream true k)) (base r x y) (base t x y) false v) :
    Run w B (.loop (stream true k)) (base (putTree f.toInput r) x y)
      (base t x y) false (putTree (widen k f) v) := by
  induction f generalizing r v with
  | atom i =>
    have g := Run.more (atom_step i sz le) tail
    simpa only [widen,CTL.Formula.toInput,putTree_append,List.nil_append] using
      (show Run w B (.loop (stream true k)) _ _ false (putTree (.atom i : InputFormula k p) ([] ++ v))
        from by rw [putTree_append]; exact g)
  | neg f ih => exact .more neg_step (ih ok tail)
  | disj f g ih jh => exact .more or_step (ih ok.1 (jh ok.2 tail))
  | next q f ih =>
    cases q <;> simp only [Small] at ok
    · exact .more next_step (ih ok tail)
  | always q f ih =>
    cases q <;> simp only [Small] at ok
    · exact .more always_step (ih ok tail)
  | «until» => contradiction

theorem stream_all (f : F p) (ok : Small f) (sz : x.length = indexWidth p) (le : x.length ≤ B) :
    Run w B (.loop (stream true k)) (base (putTree f.toInput []) x y)
      (base [] x y) false (putTree (widen k f) []) :=
  stream_tree f ok sz le (.done (bit_nil ..))

theorem stream_first (f : F p) (ok : Small f) (sz : x.length = indexWidth p) (le : x.length ≤ B) :
    ∃ t, Run w B (.loop (stream false 1)) (base (putTree f.toInput r) x y)
      (base t x y) false (putTree (.atom f.toInput.decode.baseAtom : InputFormula 1 p) []) := by
  induction f generalizing r with
  | atom i => exact ⟨_,.done (atom_step i sz le)⟩
  | neg f ih =>
    obtain ⟨t,g⟩ := ih (r := r) ok
    exact ⟨_,.more neg_step g⟩
  | disj f g ih _ =>
    obtain ⟨t,a⟩ := ih (r := putTree g.toInput r) ok.1
    exact ⟨_,.more or_step a⟩
  | next q f ih =>
    cases q <;> simp only [Small] at ok
    · obtain ⟨t,g⟩ := ih (r := r) ok
      exact ⟨_,.more next_step g⟩
  | always q f ih =>
    cases q <;> simp only [Small] at ok
    · obtain ⟨t,g⟩ := ih (r := r) ok
      exact ⟨_,.more always_step g⟩
  | «until» => contradiction

end ATL.Complexity.Serial
