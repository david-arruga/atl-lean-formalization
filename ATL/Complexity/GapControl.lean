import ATL.Complexity.GapTape
import ATL.Complexity.InputCursor

/-! Triple the states. After a simulated transition the control
remembers its target and direction until it sees a visible cell.
A stationary transition uses the right scanner on a visible cell. -/
namespace ATL.Complexity.GapControl
open TickPath DecisionLink GapTape

variable {a h n : Nat}
abbrev State (n : Nat) := Fin (n+(n+n))
def base (p : Fin n) : State n := ⟨p.val,by omega⟩
def seek (p : Fin n) (m : Motion) : State n :=
  match m with
  | .left => ⟨n+p.val,by omega⟩
  | _ => ⟨n+(n+p.val),by omega⟩

def launch (h : Nat) (c : Instruction n a) : Instruction (n+(n+n)) (a+h) :=
  ⟨seek c.target c.move,visible h c.write,c.move⟩

def scan (p : Fin n) (m : Motion) (x : Symbol (a+h)) : Instruction (n+(n+n)) (a+h) :=
  match decode a h x with
  | none => ⟨seek p m,x,m⟩
  | some _ => ⟨base p,x,.stay⟩

def sim (M : Machine n a) (h : Nat) : Machine (n+(n+n)) (a+h) where
  start := base M.start
  answer p := if lt : p.val < n then M.answer ⟨p.val,lt⟩ else none
  transition p x :=
    if lt : p.val < n then launch h (M.transition ⟨p.val,lt⟩ ((decode a h x).getD .blank))
    else if mid : p.val < n+n then scan (a := a) (h := h) ⟨p.val-n,by omega⟩ .left x
    else scan (a := a) (h := h) ⟨p.val-(n+n),by omega⟩ .right x

variable (M : Machine n a) (g : Gap h) (p : Fin n) (s : Tape a)

theorem answer (h : Nat) : (sim M h).answer (base p) = M.answer p := by simp [sim,base]

theorem live (h : Nat) (m : Motion) : (sim M h).answer (seek p m) = none := by
  cases m <;> simp [sim,seek,show ¬ n+p.val < n by omega,show ¬ n+(n+p.val) < n by omega]

theorem transition (m : Motion) (x : Symbol (a+h)) :
    (sim M h).transition (seek p m) x =
      scan (a := a) (h := h) p (if m = .stay then .right else m) x := by
  cases m <;> simp [sim,seek,show ¬ n+p.val < n by omega,show ¬ n+(n+p.val) < n by omega,
    show n+p.val < n+n by omega,show ¬ n+(n+p.val) < n+n by omega,
    show n+(n+p.val)-(n+n) = p.val by omega]

theorem arrive (m : Motion) (i : Int) :
    Path (sim M h) ⟨seek p m,addr g i,expand g s⟩ 1 ⟨base p,addr g i,expand g s⟩ := by
  have a := InputCursor.unchanged (live M p h m) (s := expand g s)
    (i := addr g i) (q := base p) (m := .stay) rfl
    (by rw [transition,scan,outside])
  simpa only [Motion.offset,Int.add_zero] using a

theorem travel (m : Motion) (ne : m ≠ .stay) (j : Int)
    (lo : g.cut ≤ j) (hi : j < g.cut+g.width) :
    Path (sim M h) ⟨seek p m,j,expand g s⟩ 1 ⟨seek p m,j+m.offset,expand g s⟩ :=
  InputCursor.unchanged (live M p h m) rfl (by rw [transition,if_neg ne,scan,inside g s lo hi])

end ATL.Complexity.GapControl
