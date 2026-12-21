import ATL.Encoding.RelationGatherOuter

/-! Drop the auxiliary profile stream. Each length header determines
how many bits to discard and pays for exactly one unary destination.
No test of the suffix is needed. -/
namespace ATL.Encoding.Listed.Relation.VM.Gather
open Forward Stack Group Wire.Pull.Path ActionBits

def clean (p : PC) (m : Word) (n : Nat) (y d o : Word) : Local.State PC :=
  ⟨p,{uniform [] with menu := m, size := List.replicate n true, right := y, dst := d, out := o}⟩

variable (m y d o : Word)

theorem count (n i : Nat) :
    Local.run prog (n+1) (clean .count m i (putHeader n y) d o) =
      clean .discard m (i+n) y d o := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [show i+n.succ = i.succ+n by omega]
    exact ih i.succ

theorem discard (z : Word) :
    Local.run prog (z.length+1) (clean .discard m z.length (z ++ y) d o) =
      clean .advance m 0 y d o := by
  induction z with
  | nil => rfl
  | cons c z ih => exact ih

theorem advance (n : Nat) :
    Local.run prog (n+1) (clean .advance m 0 y (putHeader n d) o) =
      clean .drain m 0 y d o := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def weight (rs : List Line) := (actions rs).length + (destinations rs).length

theorem weight_cons (z : Spine) (n : Nat) (rs : List Line) :
    weight ((z,n)::rs) = 2*(pack z).length+n+2+weight rs := by
  change (chunk z ++ actions rs).length + (putHeader n [] ++ destinations rs).length = _
  simp only [chunk,Layer.chunk,List.length_append,putHeader_length,List.length_nil,weight]
  omega

def drainTime (rs : List Line) := weight rs + 2*rs.length

theorem drain (rs : List Line) :
    Local.run prog (drainTime rs) (clean .drain m 0 (actions rs) (destinations rs ++ d) o) =
      clean .drain m 0 [] d o := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨z,n⟩ := r
    let a := pack z
    have g := count m (a ++ actions rs) (putHeader n (destinations rs ++ d)) o a.length 0
    rw [Nat.zero_add] at g
    have b := discard m (actions rs) (putHeader n (destinations rs ++ d)) o a
    have e := join (join g b) (advance m (actions rs) (destinations rs ++ d) o n)
    have h : drainTime ((z,n)::rs) =
        (a.length+1+(a.length+1)+(n+1)+drainTime rs)+1 := by
      rw [drainTime,drainTime,weight_cons,List.length_cons]
      unfold a
      omega
    change Local.run prog _ (clean .drain m 0 (putHeader a.length a ++ actions rs)
      ((putHeader n [] ++ destinations rs) ++ d) o) = _
    rw [h,Local.run,List.append_assoc,← putHeader_append,← putHeader_append,List.nil_append]
    have s : Local.step prog
        (clean .drain m 0 (putHeader a.length (a ++ actions rs))
          (putHeader n (destinations rs ++ d)) o) =
        clean .count m 0 (putHeader a.length (a ++ actions rs))
          (putHeader n (destinations rs ++ d)) o := by
      cases a.length <;> rfl
    rw [s]
    exact join e ih

def time (m : Word) (rs : List Line) := total m rs rs + 1 + drainTime rs + 1
def finish (m d o : Word) := clean .done m 0 [] d o

theorem first (rs : List Line) (ok : fits m rs) :
    let a := outer m rs rs d o
    Local.run prog (time m rs) a = finish m d (push (encoded (groups m rs)) o) ∧
    ∀ j, prog.final (Local.run prog j a).pc = true ↔ time m rs ≤ j := by
  have g := walk m rs rs d o ok ok
  rw [blocks_eq] at g
  let v := (groups m rs).flatMap block
  have h : Local.run prog 1 (outer m [] rs d (push v o)) =
      clean .drain m 0 (actions rs) (destinations rs ++ d) (false :: push v o) := rfl
  rw [encoded,push_append]
  exact Local.halt prog (join (join g h) (drain m d (false :: push v o) rs)) rfl rfl rfl

end ATL.Encoding.Listed.Relation.VM.Gather
