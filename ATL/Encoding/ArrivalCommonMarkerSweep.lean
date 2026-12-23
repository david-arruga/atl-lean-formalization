import ATL.Encoding.ArrivalCommonMarker

namespace ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
open Physical Complexity

theorem pivot (x : Word) (c : Bool) :
    move (next x) ⟨some c,.left⟩ = located (x ++ [c]) ((x.length : Int)-1) :=
  Travel.turn _ _ _

theorem sweep (x : Word) (b c : Bool) (y : Word) (h : 2 ≤ x.length) :
    run (y.length+1) ⟨.write b c,place y,mask (next x)⟩ =
      ⟨.back b,place [],mask (located (x ++ c::y) ((x.length : Int)+y.length-1))⟩ := by
  induction y generalizing x c with
  | nil =>
    have keep : move (place []) ⟨none,.stay⟩ = place [] := stay _
    have ne : (next x).head ≠ 1 := by simp only [next,located]; omega
    simp only [List.length_nil,run,step,top,List.head?_nil,rule,keep,commute _ _ ne,
      pivot,Int.natCast_zero,Int.add_zero]
  | cons d y ih =>
    have ne : (next x).head ≠ 1 := by simp only [next,located]; omega
    rw [List.length_cons,run,step,top,List.head?_cons,rule]
    simp only [pop,commute _ _ ne,append]
    rw [ih (x ++ [c]) d (by simp; omega),List.append_assoc,List.singleton_append]
    simp only [List.length_append,List.length_singleton]
    rw [show (((x.length+1 : Nat) : Int)+y.length-1) =
      (x.length : Int)+(↑(y.length+1 : Nat))-1 by omega]

theorem inward (w : Word) (b : Bool) (n : Nat) (h : n+2 ≤ w.length) :
    run n ⟨.back b,place [],mask (located w (↑n+1))⟩ =
      ⟨.back b,place [],mask (located w 1)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let j := n+2
    have ne : (located w j).head ≠ 1 := by unfold j located; simp; omega
    have sc : Physical.scan (mask (located w j)) = Physical.scan (located w j) := by
      simp only [mask,Physical.scan,if_neg ne]
    have someBit : (Physical.scan (located w j)).isSome = true := by
      rw [interior w j (by unfold j; omega)]; rfl
    rw [show ((↑(n+1 : Nat) : Int)+1) = j by unfold j; omega,run,step,sc]
    simp only [rule,someBit,if_true,stay,commute _ _ ne,slide,Motion.offset]
    rw [show (j : Int) + -1 = n+1 by unfold j; omega]
    exact ih (by omega)

theorem before (a b c : Bool) (x : Word) :
    run (3+(x.length+1)+x.length) (boot (a::b::c::x)) =
      ⟨.back b,place [],mask (located (a::b::c::x) 1)⟩ := by
  rw [add,add,third,sweep _ _ _ _ (by simp)]
  rw [show ((↑[a,b].length : Int)+x.length-1) = ↑x.length+1 by simp; omega]
  exact inward (a::b::c::x) b x.length (by simp)

theorem close (a b : Bool) (x : Word) :
    step ⟨.back b,place [],mask (located (a::b::x) 1)⟩ = final (a::b::x) := by
  have sc : Physical.scan (mask (located (a::b::x) 1)) = none := rfl
  simp only [step,rule,sc,Option.isSome_none,Bool.false_eq_true,if_false,stay,fill,final]

end ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker
