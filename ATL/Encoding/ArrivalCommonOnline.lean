import ATL.Encoding.ArrivalCommonCausal

/-! The marker machine is online. During the first n observations,
only the first n symbols can affect its destination or control. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
open Physical

def reading : PC → Prop
  | .back _ | .done => False
  | _ => True

theorem consume (q : PC) (d : Physical.Tape) (a : Bool) (h : reading q) :
    ∃ r t, reading r ∧ ∀ u, step ⟨q,place (a::u),d⟩ = ⟨r,place u,t⟩ := by
  refine ⟨(rule q (some a) (Physical.scan d)).1,
    move d (rule q (some a) (Physical.scan d)).2.2,?_,?_⟩
  · cases q <;> simp_all [reading,rule]
  · intro u
    cases q <;> simp_all [reading,step,top,rule,pop]

theorem common (p : Word) (q : PC) (d : Physical.Tape) (h : reading q) :
    ∃ r t, reading r ∧ ∀ u, run p.length ⟨q,place (p ++ u),d⟩ = ⟨r,place u,t⟩ := by
  induction p generalizing q d with
  | nil => exact ⟨q,d,h,fun u => rfl⟩
  | cons a p ih =>
    obtain ⟨r,t,hr,e⟩ := consume q d a h
    obtain ⟨s,v,hs,g⟩ := ih r t hr
    refine ⟨s,v,hs,fun u => ?_⟩
    rw [List.length_cons,List.cons_append,run,e,g]

theorem same_dest (w u : Word) (n : Nat) (h : n ≤ w.length) :
    (run n (boot w)).dest = (run n (boot (w ++ u))).dest := by
  obtain ⟨q,d,_,e⟩ := common (w.take n) .start (place []) trivial
  rw [List.length_take,Nat.min_eq_left h] at e
  have a := e (w.drop n)
  have b := e (w.drop n ++ u)
  rw [List.take_append_drop] at a
  rw [← List.append_assoc,List.take_append_drop] at b
  rw [boot,boot,a,b]

def online : Online where
  dest w n := (run n (boot w)).dest
  halt := ticks
  initial _ := rfl
  steps w i n := by rw [add]; exact path _ _
  correct w := by rw [(first_halt w).1]; rfl
  causal w u n h := by
    refine ⟨same_dest w u n h,?_⟩
    unfold ticks
    rw [List.length_append]
    omega

theorem optimal (A : Online) (no_slower : ∀ w, A.halt w ≤ online.halt w) :
    ∀ w, A.halt w = online.halt w := by
  intro w
  apply Nat.le_antisymm (no_slower w)
  apply Classical.byContradiction
  intro h
  have fast : A.halt w < online.halt w := Nat.lt_of_not_ge h
  have short := A.penalty w [false] (by decide) fast
  have slow := no_slower (w ++ [false])
  have read := A.inspect_end w
  change A.halt w < ticks w at fast
  change A.halt (w ++ [false]) ≤ ticks (w ++ [false]) at slow
  simp only [ticks,List.length_append,List.length_singleton] at fast short slow
  omega

end ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
