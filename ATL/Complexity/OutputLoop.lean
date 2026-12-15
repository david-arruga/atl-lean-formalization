import ATL.Complexity.PaddedIndex

/-! Composition and iteration of register routines that may emit bits. -/
namespace ATL.Complexity.OutputLoop
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding

variable {n m h lo b : Nat} {w xs ys : Word} {M : Transducer n 1} {N : Transducer m 1}
  {x y : Internal n 1 w} {i : Position w} {R : Routine} {t u v : Tape} {f g : Bool}

/-- Each step charges the destination head. The caller charges the entry.
Empty segments allow deletion of frozen ticks during control relabelling. -/
inductive Segment (M : Transducer n 1) (h : Nat) :
    Internal n 1 w → Internal n 1 w → Word → Prop where
  | refl {x : _} : Segment M h x x []
  | step {x y : _} {o : Option Bool} : M.tick x = (y,o) → y.head ≤ h → Segment M h x y o.toList
  | join {x y z : _} {a b : Word} : Segment M h x y a → Segment M h y z b → Segment M h x z (a++b)

theorem silent (s : Silent M lo h x y) : Segment M h x y [] := by
  induction s with
  | step _ _ _ le tick => exact .step tick le
  | trans _ _ left right => exact left.join right

theorem Segment.transfer (s : Segment M h x y xs) {p : Fin n → Fin m}
    (sim : N.Simulates M p) : Segment N h (relabel p x) (relabel p y) xs := by
  induction s with
  | refl => exact .refl
  | @step x y o eq le =>
    cases live : M.halt x.control with
    | false => exact .step (by rw [sim x live,eq]) le
    | true =>
      simp [tick,live] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact .refl
  | join _ _ left right => exact left.join right

theorem Segment.realize (s : Segment M h x y xs) (entry : M.run w b = x)
    (bound : h < M.space w b) :
    ∃ d, M.run w d = y ∧ M.output w d = M.output w b ++ xs ∧ M.space w d = M.space w b := by
  induction s generalizing b with
  | refl => exact ⟨b,entry,(List.append_nil _).symm,rfl⟩
  | @step x y o eq le =>
    have next : M.run w (b+1) = y := by rw [Transducer.run,entry,eq]
    refine ⟨b+1,next,by rw [output,entry,eq],?_⟩
    rw [space,next]
    omega
  | join _ _ left right =>
    obtain ⟨j,mid,one,peak⟩ := left entry bound
    obtain ⟨d,last,two,total⟩ := right mid (by rwa [peak])
    rw [one,List.append_assoc] at two
    exact ⟨d,last,two,total.trans peak⟩

def Call (i : Position w) (h : Nat) (R : Routine) (t u : Tape) (f : Bool) (xs : Word) :=
  Segment R.runOn h (cell i R.runOn.start h t) (cell i (R.exit f) h u) xs

theorem quiet (s : Exec i lo h R t u f) : Call i h R t u f [] := silent s

open Control in
theorem branch (K : Bool → Routine) (test : Call i h R t u f xs)
    (arm : Call i h (K f) u v g ys) : Call i h (Control.branch R K) t v g (xs++ys) := by
  have one : Segment (machine R K) h (cell i (route R K R.runOn.start) h t)
      (cell i (route R K (R.exit f)) h u) xs := Segment.transfer test (test_sim R K)
  have two : Segment (machine R K) h (cell i (enter R K f (K f).runOn.start) h u)
      (cell i (enter R K f ((K f).exit g)) h v) ys := Segment.transfer arm (arm_sim R K f)
  rw [handoff] at one
  rw [finish] at two
  exact one.join two

open RegisterLoop

theorem redirect (s : Call i h R t u f xs) :
    Segment (untilTrue R).runOn h (cell i R.runOn.start h t)
      (cell i (route R (R.exit f)) h u) xs := by
  have e : route R R.runOn.start = R.runOn.start := by simp [route,R.distinct]
  rw [← e]
  exact Segment.transfer s (simulation R)

theorem last (s : Call i h R t u true xs) : Call i h (untilTrue R) t u true xs := by
  have ne : R.exit true ≠ R.exit false := by
    intro e
    have := congrArg R.readFlag e
    simp only [R.decode] at this
    contradiction
  have z := redirect s
  rw [route,if_neg ne] at z
  exact z

theorem more (s : Call i h R t u false xs) (tail : Call i h (untilTrue R) u v true ys) :
    Call i h (untilTrue R) t v true (xs++ys) := by
  have z := redirect s
  rw [route,if_pos rfl] at z
  exact z.join tail

theorem chain_run {s : Nat}
    (callProof : Call i h R t u f xs) (first : M.FirstHalt w s)
    (input : (M.run w s).input = i) (head : (M.run w s).head = h)
    (tape : (M.run w s).tape = t) :
    let N := M.chain R.runOn
    ∃ v, N.FirstHalt w v ∧ N.run w v = cell i (rightLabel n (R.exit f)) h u ∧
      N.output w v = M.output w s ++ xs ∧ N.space w v = M.space w s := by
  obtain ⟨eq,oe,sz⟩ := Simulates.prefix (chain_left M R.runOn) rfl first s (Nat.le_refl _)
  have entry : (M.chain R.runOn).run w s =
      cell i (rightLabel n R.runOn.start) h t := by
    rw [eq]
    have stopM := first.1
    unfold Halted at stopM
    unfold relabel leftLabel
    rw [if_pos stopM,input,head,tape]
    rfl
  have bound := M.head_lt w s
  rw [head,← sz] at bound
  obtain ⟨b,last,o,budget⟩ := (Segment.transfer callProof (chain_right M R.runOn)).realize entry bound
  rw [oe] at o
  have halt : (M.chain R.runOn).Halted w b := by
    unfold Halted
    rw [last]
    simp only [chain,relabel,cell,rightLabel,Nat.add_sub_cancel_left]
    split
    · omega
    · exact R.final f
  obtain ⟨v,le,firstV⟩ := LengthNavigation.earliest b halt
  obtain ⟨fr,fo⟩ := (M.chain R.runOn).frozen firstV.1 le
  have sv : s ≤ v := by
    apply Nat.le_of_not_gt
    intro lt
    have stuck := ((M.chain R.runOn).frozen firstV.1 (Nat.le_of_lt lt)).1
    have dead := firstV.1
    unfold Halted at dead
    rw [← stuck,entry] at dead
    simp [cell,chain,rightLabel,R.live] at dead
  have mono := (M.chain R.runOn).space_mono (w := w) sv
  have upper := (M.chain R.runOn).space_mono (w := w) le
  exact ⟨v,firstV,fr.symm.trans last,fo.symm.trans o,by omega⟩

theorem Segment.widen {h' : Nat} (s : Segment M h x y xs) (le : h ≤ h') :
    Segment M h' x y xs := by
  induction s with
  | refl => exact .refl
  | step eq r => exact .step eq (Nat.le_trans r le)
  | join _ _ one two => exact one.join two

/-- Execute one marker to the left, then return carrying the exit flag. -/
theorem farther {p : Nat} (before : Neighbours t p h) (after : Neighbours u p h)
    (inner : Call i p R t u f xs) : Call i h R.farther t u f xs := by
  have left := (silent (to_left i before)).transfer (chain_left (seek false) R.returning)
  have mid := (Segment.widen inner (Nat.le_of_lt before.lt)).transfer R.inner_sim
  have right := (silent (to_right i after)).transfer (R.return_sim f)
  have route : R.route (R.exit f) = R.liftLane f 0 := by
    simp [Routine.route,R.final,R.decode,Routine.liftLane]
  have middle : Segment R.returning h (cell i R.returning.start p t)
      (cell i (R.liftLane f 0) p u) xs := by
    rw [← route]
    exact mid
  have both := middle.join right
  rw [List.append_nil] at both
  exact left.join (both.transfer (chain_right (seek false) R.returning))

end ATL.Complexity.OutputLoop
