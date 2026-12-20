import ATL.Encoding.ListedProfileWalk
import ATL.Encoding.ListedStateScan

namespace ATL.Encoding.Listed.Wire.Pull.Path
open Schedule

variable {k p q : Nat}

def evaluate (m : Walk) (read : Read k p q) (s : Spine) :=
  let t := walk m read (List.finRange k) s
  let hit := (StateDigits.intersection t.1.1.1).1
  (((hit.1,t.1.1.2 + hit.2),t.1.2),t.2)

theorem evaluate_eq (m : Walk) (read : Read k p q) {d : Menus k} (j : Joint d) :
    evaluate m read (encodeJoint j) =
      (Schedule.evaluate read (fun a => (j a).val),per m k) := by
  simp only [evaluate,StateDigits.intersection_eq,select_eq,Schedule.evaluate]

def emit (m : Walk) (read : Read k p q) : List Spine → (Row.Report × Log) × Nat
  | [] => ((⟨true,[],0⟩,[]),0)
  | j :: js =>
    let h := evaluate m read j
    let t := emit m read js
    let n := h.1.1.2 + t.1.1.inspections
    let report := match h.1.1.1 with
      | none => Row.Report.mk false t.1.1.bits n
      | some v => Row.Report.mk t.1.1.ok (putIndex v t.1.1.bits) n
    ((report,h.1.2 ++ t.1.2),h.2+t.2)

theorem emit_eq (m : Walk) (read : Read k p q) {d : Menus k} (js : List (Joint d)) :
    emit m read (js.map encodeJoint) = (Schedule.emit read js,js.length*per m k) := by
  induction js with
  | nil => simp [emit,Schedule.emit]
  | cons j js ih =>
    simp only [List.map_cons,emit,evaluate_eq,ih,Schedule.emit,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (per m k)]
    cases (Schedule.evaluate read (fun a => (j a).val)).1.1 <;> rfl

structure Run where
  report : Row.Report
  log : Log
  cells : Nat
  actions : Nat
  reads : Nat

def run (m : Walk) (read : Read k p q) (d : Menus k) : Run :=
  let b := build d
  let e := emit m read b.items
  ⟨e.1.1,e.1.2,b.cells,b.actions,e.2⟩

theorem run_eq (m : Walk) (read : Read k p q) (d : Menus k) :
    let b := (generate d).1
    let e := Schedule.emit read b.1
    run m read d = ⟨e.1,e.2,b.2,b.2-1,entries d * per m k⟩ := by
  obtain ⟨items,cells,_,act⟩ := build_eq d
  have h := count d
  rw [items,List.length_map] at h
  have a : (build d).actions = (generate d).1.2-1 := by omega
  simp only [run,items,emit_eq,cells,a,h]

theorem same_report (read : Read k p q) (d : Menus k) :
    let a := run .restart read d
    let b := run .cursor read d
    a.report = b.report ∧ a.log = b.log ∧ a.actions = b.actions := by
  simp [run_eq]

theorem cursor_actions (read : Read k p q) (d : Menus k) :
    (run .cursor read d).reads = entries d * k := by simp [run_eq,per]

theorem restart_actions (read : Read k p q) (d : Menus k) :
    2 * (run .restart read d).reads = entries d * k * (k+1) := by
  simp only [run_eq,per]
  rw [Nat.mul_left_comm,double_triangle,Nat.mul_assoc]

end ATL.Encoding.Listed.Wire.Pull.Path
