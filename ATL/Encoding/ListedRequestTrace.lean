import ATL.Encoding.ListedDirectoryEndpoint

namespace ATL.Encoding.Listed.Wire.Pull.Schedule
open Block

abbrev Log := List (Nat × Nat)
abbrev Read (k p q : Nat) := Fin k → (Vector Bool p × Menu q) × Log

variable {k p q : Nat}

def model (r : Row k p q) (tag : Fin k → Log) : Read k p q :=
  fun a => ((r.labels,⟨r.moves a,r.positive a⟩),tag a)

def select (read : Read k p q) (j : Fin k → Nat) :
    List (Fin k) → (List (List (Fin q)) × Nat) × Log
  | [] => (([],1),[])
  | a :: as =>
    let cell := read a
    let x := pick cell.1.2.val (j a)
    let rest := select read j as
    ((x.1 :: rest.1.1,x.2 + rest.1.2 + 1),cell.2 ++ rest.2)

theorem select_eq (r : Row k p q) (tag : Fin k → Log) (j : r.Profile) (as : List (Fin k)) :
    select (model r tag) (fun a => (j a).val) as = (r.select j as,as.flatMap tag) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [select,ih,model,Row.select,List.flatMap_cons]

def evaluate (read : Read k p q) (j : Fin k → Nat) :=
  let xs := select read j (List.finRange k)
  let hit := resolve xs.1.1
  ((hit.1,xs.1.2 + hit.2),xs.2)

theorem evaluate_eq (r : Row k p q) (tag : Fin k → Log) (j : r.Profile) :
    evaluate (model r tag) (fun a => (j a).val) =
      (r.evaluate j,(List.finRange k).flatMap tag) := by
  simp only [evaluate,select_eq,Row.evaluate]

def emit (read : Read k p q) {d : Menus k} : List (Joint d) → Row.Report × Log
  | [] => (⟨true,[],0⟩,[])
  | j :: js =>
    let h := evaluate read (fun a => (j a).val)
    let t := emit read js
    let n := h.1.2 + t.1.inspections
    let report := match h.1.1 with
      | none => Row.Report.mk false t.1.bits n
      | some v => Row.Report.mk t.1.ok (putIndex v t.1.bits) n
    (report,h.2 ++ t.2)

def repeatLog (u : Log) : Nat → Log
  | 0 => []
  | n+1 => u ++ repeatLog u n

theorem repeat_length (u : Log) (n : Nat) : (repeatLog u n).length = n*u.length := by
  induction n with
  | zero => simp [repeatLog]
  | succ n ih => rw [repeatLog,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem emit_eq (r : Row k p q) (tag : Fin k → Log) (js : List r.Profile) :
    emit (model r tag) js = (r.emit js,repeatLog ((List.finRange k).flatMap tag) js.length) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [emit,evaluate_eq,ih,Row.emit,List.length_cons,repeatLog]
    cases (r.evaluate j).1 <;> rfl

end ATL.Encoding.Listed.Wire.Pull.Schedule
