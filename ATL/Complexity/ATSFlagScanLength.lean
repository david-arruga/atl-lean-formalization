import ATL.Complexity.ATSFlagScanTables

/-! Exact bit costs of the flag traversals. At each state there is one
challenger menu of the given arity and one two-action menu for each
variable. Every action makes a complete pass over the candidates. -/
namespace ATL.Complexity.ATSFlagScan
open Encoding
variable {α β : Type} {m n p : Nat}

theorem packed {f : α → Word} {g : β → α} (xs : List β) (d : Nat)
    (h : ∀ a, (f (g a)).length = d) :
    (pack f (xs.map g)).length = xs.length*(d+1)+1 := by
  induction xs with
  | nil => simp [pack]
  | cons a xs ih =>
    rw [List.map_cons,pack_cons,List.length_cons,List.length_append,h,ih,
      List.length_cons,Nat.succ_mul]
    omega

theorem flags_length (w : Word) : (flags w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    unfold flags at *
    rw [pack_cons,List.length_cons,List.length_append,ih]
    simp only [List.length_cons,List.length_nil]
    omega

def menuSize (N d : Nat) := d*(2*N+2)+1
def lineSize (N p r d : Nat) := 2*p+1 + (menuSize N d+1 + (r*(menuSize N 2+1)+1))
def footprint (N p r d : Nat) := N*(lineSize N p r d+1)+1

theorem menu_length (N : Nat) (xs : List α) (g : α → Word) (h : ∀ a, (g a).length = N) :
    (menu (xs.map g)).length = menuSize N xs.length :=
  packed xs (2*N+1) (fun a => by rw [flags_length,h])

theorem row_length (N d : Nat) (l : Word) (xs : List α) (g : Option α → List Word)
    (c : (menu (g none)).length = menuSize N d)
    (h : ∀ a, (menu (g (some a))).length = menuSize N 2) :
    (row ⟨l,(none :: xs.map some).map g⟩).length = lineSize N l.length xs.length d := by
  have b := packed (f:=menu) (g:=fun a => g (some a)) xs (menuSize N 2) h
  simp only [row,List.length_append,flags_length,List.map_cons,List.map_map,Function.comp_def]
  rw [pack_cons,List.length_cons,List.length_append,c,b,lineSize]
  omega

namespace One
open ATSClauses
variable (x : Instance m n) (s : State n)

theorem moves_length (a : Player m) :
    (ATSFlagScan.menu (moves x s a)).length = menuSize (8*n+1) (actions n a).length :=
  menu_length _ (actions n a) (choices x s a) (by intro a; rw [choices,List.length_map,states_length])

theorem line_length : (row (line x s)).length = lineSize (8*n+1) 1 m n := by
  have b := row_length (8*n+1) n [label x s] (List.finRange m) (moves x s)
    (by rw [moves_length]; change menuSize _ (List.finRange n).length = _; rw [List.length_finRange])
    (by intro a; rw [moves_length]; rfl)
  rw [List.length_finRange] at b
  exact b

end One

theorem clause_length (x : ATSClauses.Instance m n) :
    (bits (clause x)).length = footprint (8*n+1) 1 m n := by
  unfold bits clause footprint
  rw [packed _ _ (One.line_length x),ATSClauses.states_length]

namespace Seq
open ATSSNSAT
variable (x : Instance m n p) (s : State n p)

theorem moves_length (a : Player m p) :
    (ATSFlagScan.menu (moves x s a)).length = menuSize ((8*n+3)*p) (actions n a).length :=
  menu_length _ (actions n a) (choices x s a) (by intro a; rw [choices,List.length_map,states_length])

theorem line_length :
    (row (line x s)).length = lineSize ((8*n+3)*p) 2 (m+p) (n+p) := by
  have b := row_length ((8*n+3)*p) (n+p) [label x s 0,label x s 1] (both m p) (moves x s)
    (by rw [moves_length]; change menuSize _ (both n p).length = _; rw [both_length])
    (by intro a; rw [moves_length]; rfl)
  rw [both_length] at b
  exact b

end Seq

theorem sequential_length (x : ATSSNSAT.Instance m n p) :
    (bits (sequential x)).length = footprint ((8*n+3)*p) 2 (m+p) (n+p) := by
  unfold bits sequential footprint
  rw [packed _ _ (Seq.line_length x),ATSSNSAT.states_length]

end ATL.Complexity.ATSFlagScan
