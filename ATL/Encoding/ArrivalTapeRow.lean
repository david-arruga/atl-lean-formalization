import ATL.Encoding.ArrivalTape

/-! Each proposal reads the whole serialized row cache. -/
namespace ATL.Encoding.Listed.Forward.Tape
open Tags Wire.Pull.Header Slices
variable {k p : Nat}

def probe (w n a i : Nat) (t : Word) : (List Word × Nat) × Nat :=
  match scan w a i n t with
  | none => (([],0),0)
  | some r => ((r.fields,r.probes),r.passed)

theorem probe_eq (u b : Nat) (ws : List Word) (h : b+ws.length ≤ u) (a i : Nat) :
    let xs := (mark u (build b) ws).1
    probe (indexWidth u) ws.length a i (stream xs) = (select a i xs,passed xs) := by
  let xs := (mark u (build b) ws).1
  have e := scan_eq (indexWidth u) a i xs [] (widths u b ws h)
  rw [List.append_nil,show xs.length = ws.length from (metrics u b ws h).1] at e
  change probe _ _ _ _ (stream xs) = _
  rw [probe,e]

structure Result where
  block : BlockResult
  written : Nat
  visits : Nat

def usingCache (u : Nat) (c : Counter) (r : Part k p) (cache : List Word) : Result :=
  let m := mark u c cache
  let t := stream m.1
  let scans := (List.finRange k).map fun a =>
    (List.finRange (r.menus a).val).map fun i =>
      probe (indexWidth u) cache.length a.val i.val t
  let groups := scans.map fun g => g.map Prod.fst
  let bits := r.labels.toList ++ groups.flatMap Tags.menu
  let reads := (groups.map fun g => (g.map Prod.snd).sum).sum
  let cost := (scans.map fun g => (g.map Prod.snd).sum).sum
  ⟨⟨⟨bits,ActionBits.size cache,reads⟩,m.2,((m.1.map Prod.snd).map List.length).sum⟩,
    t.length,cost⟩

def render (u : Nat) (c : Counter) (r : Part k p) : Result :=
  usingCache u c r (ActionBits.store r.menus)

theorem render_eq (u b : Nat) (r : Part k p) (h : b+entries r.menus ≤ u) :
    let xs := (mark u (build b) (ActionBits.store r.menus)).1
    render u (build b) r = ⟨Tags.render u (build b) r,(stream xs).length,
      choices r.menus * passed xs⟩ := by
  have fit : b+(ActionBits.store r.menus).length ≤ u := by rw [Tags.count]; exact h
  have sum (as : List (Fin k)) (n : Nat) :
      (as.map fun a => (r.menus a).val*n).sum =
        (as.map fun a => (r.menus a).val).sum * n := by
    induction as with
    | nil => simp
    | cons a as ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]
  simp only [render,usingCache,Tags.render,Tags.proposals,choices,probe_eq _ _ _ fit,List.map_map,
    Function.comp_def,List.map_const',List.length_finRange,List.sum_replicate_nat,sum]
  rfl

theorem row_limits (u b N : Nat) (r : Part k p) (h : b+entries r.menus ≤ u)
    (ch : choices r.menus ≤ N) (wi : indexWidth u ≤ N) :
    let t := render u (build b) r
    t.written ≤ entries r.menus*(4*N) ∧ t.visits ≤ entries r.menus*(6*N*N) := by
  have fit : b+(ActionBits.store r.menus).length ≤ u := by rw [Tags.count]; exact h
  obtain ⟨_,l,c⟩ := metrics u b _ fit
  rw [Tags.count] at l c
  have a := Nat.le_trans (ActionBits.storage r.menus) (Nat.mul_le_mul_left _ ch)
  have := indexWidth_pos u
  have g := Nat.mul_le_mul_left (entries r.menus) (show 1+indexWidth u ≤ 2*N by omega)
  have f := Nat.mul_le_mul_left (entries r.menus) (show 1+2*indexWidth u ≤ 3*N by omega)
  rw [render_eq _ _ _ h]
  dsimp only
  constructor
  · rw [l,Nat.mul_left_comm _ 4]
    rw [Nat.mul_left_comm _ 2] at g
    omega
  · rw [c,Nat.mul_comm (choices _),← Nat.mul_assoc]
    apply Nat.mul_le_mul _ ch
    rw [Nat.mul_left_comm _ 6]
    rw [Nat.mul_left_comm _ 3] at f
    omega

end ATL.Encoding.Listed.Forward.Tape
