import ATL.Encoding.ListedRadixFold

namespace ATL.Encoding.Listed.Wire.Pull.Schedule
open Block

variable {k p q : Nat}

abbrev Output := Row.Report × Nat × Nat

def measureAll (read : Read k p q) :=
  Vector.ofFn fun a =>
    let cell := read a
    let size := measure cell.1.2.val
    let n : Positive := ⟨size.1,by simp only [size,measure_eq]; exact cell.1.2.property⟩
    ((n,size.2),cell.2)

theorem measured (r : Row k p q) (tag : Fin k → Log) (a : Fin k) :
    (measureAll (model r tag))[a.val] = (r.cache[a.val],tag a) := by
  simp [measureAll,model,Row.cache]

def reference (read : Read k p q) (labels : Vector Bool p) (d : Menus k) (visited : Nat) :
    Output × Log :=
  let build := (generate d).1
  let t := emit read (d := d) build.1
  let row : Row.Report :=
    ⟨t.1.ok,labels.toList ++ (headers d (List.finRange k)).1 ++ t.1.bits,t.1.inspections⟩
  ((row,visited,build.2),t.2)

def finishWith (m : Path.Walk) (read : Read k p q) (labels : Vector Bool p)
    (d : Menus k) (visited : Nat) : Output × Log :=
  let t := Path.run m read d
  let row : Row.Report :=
    ⟨t.report.ok,labels.toList ++ (headers d (List.finRange k)).1 ++ t.report.bits,
      t.report.inspections⟩
  ((row,visited,t.cells),t.log)

def finish := @finishWith k p q .cursor

theorem finish_reference (m : Path.Walk) (read : Read k p q) (labels : Vector Bool p)
    (d : Menus k) (visited : Nat) :
    finishWith m read labels d visited = reference read labels d visited := by
  simp only [finishWith,Path.run_eq,reference]

theorem finish_eq (r : Row k p q) (tag : Fin k → Log) :
    finish (model r tag) r.labels r.menus (Row.visits r.cache) =
      (r.prepared,repeatLog ((List.finRange k).flatMap tag) (entries r.menus)) := by
  have e := emit_eq r tag r.build.1
  rw [r.build_profiles,fullProfiles_length] at e
  rw [finish,finish_reference]
  unfold reference
  rw [Row.prepared_eq,Row.visits_cache]
  simp only [generate_eq,headers_eq,ProfileCost.erase]
  simp only [fullProfiles] at e
  rw [e]
  rfl

def viaVector (first : Fin k) (read : Read k p q) : Output × Log :=
  let l := read first
  let sizes := measureAll read
  let d : Menus k := fun a => sizes[a.val].1.1
  let visited := ((List.finRange k).map fun a => sizes[a.val].1.2).sum
  let t := finish read l.1.1 d visited
  (t.1,l.2 ++ ((List.finRange k).flatMap fun a => sizes[a.val].2) ++ t.2)

/-- The measured radix is consumed in the same recursion that extends
the suffix profiles and prepends the unary menu header. -/
def runRow (first : Fin k) (read : Read k p q) : Output × Log :=
  let l := read first
  let b := Radix.prepare read
  let t := Path.emit .cursor read b.product.items
  let row : Row.Report :=
    ⟨t.1.1.ok,l.1.1.toList ++ b.prefixBits ++ t.1.1.bits,t.1.1.inspections⟩
  ((row,b.visits,b.product.cells),l.2 ++ b.log ++ t.1.2)

theorem runRow_eq (first : Fin k) (read : Read k p q) :
    runRow first read = viaVector first read := by
  obtain ⟨prod,head,vis,log,_⟩ := Radix.ready read
  simp only [runRow,prod,head,vis,log,viaVector,measureAll,Vector.getElem_ofFn,Fin.eta]
  rfl

theorem run_eq (r : Row k p q) (tag : Fin k → Log) (first : Fin k) :
    runRow first (model r tag) =
      (r.prepared,tag first ++ repeatLog ((List.finRange k).flatMap tag) (entries r.menus+1)) := by
  have d : (fun a : Fin k => (measureAll (model r tag))[a.val].1.1) = r.menus := by
    rw [← r.widths_cache]
    funext a
    rw [measured]
    rfl
  rw [runRow_eq]
  unfold viaVector
  dsimp only
  rw [d]
  simp only [measured]
  change ((finish (model r tag) r.labels r.menus (Row.visits r.cache)).1,
    tag first ++ _ ++ (finish (model r tag) r.labels r.menus (Row.visits r.cache)).2) = _
  rw [finish_eq,repeatLog,List.append_assoc]

end ATL.Encoding.Listed.Wire.Pull.Schedule
