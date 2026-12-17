import ATL.Complexity.SATBoundedDecision

/-! Two independent register workspaces and a working pair of rows.
The default value of both workspaces is the current pair. The overlay
re-encodes them on every change to the working pair. -/
namespace ATL.Complexity.SATMatrixTape
open DecisionLink TrackProduct
abbrev W := SATChildView.width
abbrev D := size W W
abbrev width := size D D
abbrev Row := Tape W
abbrev Saved := Tape D
abbrev Full := Tape width

def flip {n : Nat} (v : View n n) : View n n where
  put a b := v.put b a
  get z := (v.get z).swap
  law a b := by rw [v.law]; rfl

def half := plain W W
def seed (z : Symbol D) : Symbol D :=
  let a := (half.get z).1
  half.put a a
def whole := overlay seed
def save := joinTape half
def pad (s : Row) := save s (fun _ => .blank)
def board (r : Saved) (s : Row) := joinTape whole (pad s) r
def clean (s : Row) := tape (pad s) (fun _ => (.blank : Symbol D))

theorem initial (s : Row) : board (save s s) s = clean s := by
  have e : save s s = fun j => seed (pad s j) := by
    funext j
    simp only [seed,pad,save,joinTape,half.law]
  rw [board,e]; exact TrackProduct.clean seed (pad s)

def work {n : Nat} (M : Machine n W) := lift (flip whole) (lift (flip half) M)
def port (positive : Bool) := if positive then flip half else half
def index {n : Nat} (positive : Bool) (M : Machine n W) := lift whole (lift (port positive) M)
def pair (positive : Bool) (other active : Row) := joinTape (port positive) other active

variable {n : Nat} {M : Machine n W} {i j : Int} {t : Nat} {y : Bool} {s u : Row}

theorem working (r : Saved) (h : Call M i s t y j u) :
    Call (work M) i (board r s) t y j (board r u) :=
  TrackProduct.call (flip whole) r (TrackProduct.call (flip half) (fun _ => .blank) h)

theorem saved (sign : Bool) (other v : Row) (h : Call M i s t y j u) :
    Call (index sign M) i (board (pair sign other s) v) t y j (board (pair sign other u) v) :=
  TrackProduct.call whole (pad v) (TrackProduct.call (port sign) other h)

end ATL.Complexity.SATMatrixTape
