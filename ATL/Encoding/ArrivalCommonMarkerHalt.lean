import ATL.Encoding.ArrivalCommonMarkerSweep

/-! The blank input takes a read and a singleton takes two. With at
least two bits the machine finishes one tick above the geometric floor. -/
namespace ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
open Physical

def ticks (w : Word) := max (w.length+1) (2*w.length-1)

theorem stay_done {x : Pair} (h : x.pc = .done) (n : Nat) : run n x = x := by
  have e : step x = x := by cases x; simp_all [step,rule,stay]
  induction n with
  | zero => rfl
  | succ n ih => rw [run,e,ih]

theorem penultimate (w : Word) :
    ∃ n y, ticks w = n+1 ∧ run n (boot w) = y ∧ y.pc ≠ .done ∧ step y = final w := by
  have keep : move (place []) ⟨none,.stay⟩ = place [] := stay _
  cases w with
  | nil =>
    refine ⟨0,boot [],rfl,rfl,by decide,?_⟩
    simp only [boot,step,rule,top,List.head?_nil,keep,final]
    exact congrArg (Pair.mk _ _) blank.symm
  | cons a w =>
    cases w with
    | nil =>
      refine ⟨1,⟨.first a,place [],place []⟩,rfl,?_,by simp,?_⟩
      · simp only [boot,run,step,rule,top,List.head?_cons,List.head?_nil,pop,keep]
      · simp only [step,rule,top,List.head?_nil,keep,final]
        exact congrArg (Pair.mk _ _) (by
          rw [← blank]; exact Travel.turn [] a .stay)
    | cons b w =>
      cases w with
      | nil =>
        refine ⟨2,_,rfl,enter a b [],by simp,?_⟩
        simp only [step,rule,top,List.head?_nil,keep,final]
        exact congrArg (Pair.mk _ _) (Travel.turn [a] b .left)
      | cons c x =>
        refine ⟨_,_,?_,before a b c x,by simp,close ..⟩
        simp only [ticks,List.length_cons]; omega

theorem first_halt (w : Word) :
    run (ticks w) (boot w) = final w ∧
    ∀ n, (run n (boot w)).pc = .done ↔ ticks w ≤ n := by
  obtain ⟨i,y,e,h,ne,last⟩ := penultimate w
  have fin : run (ticks w) (boot w) = final w := by rw [e,add,h,run,run,last]
  refine ⟨fin,fun n => ⟨?_,?_⟩⟩
  · intro hn
    apply Classical.byContradiction
    intro late
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
    rw [add,stay_done hn] at h
    exact ne (h ▸ hn)
  · intro hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add,fin,stay_done (x := final w) rfl]
    rfl

theorem path (n : Nat) (a : Pair) : Travel a.dest n (run n a).dest := by
  induction n generalizing a with
  | zero => exact .refl
  | succ n ih =>
    rw [run,Nat.add_comm n 1]
    have h : Travel a.dest 1 (step a).dest :=
      Travel.refl.push (rule a.pc (Physical.scan a.source) (Physical.scan a.dest)).2.2
    exact h.trans (ih _)

theorem travel (w : Word) : Travel (place []) (ticks w) (located w 0) := by
  have h := path (ticks w) (boot w)
  rw [(first_halt w).1] at h
  exact h

theorem saving (w : Word) (h : 2 ≤ w.length) :
    ticks w = distance w + 1 ∧ cost w = ticks w + 3 := by
  unfold ticks distance cost
  omega

end ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
