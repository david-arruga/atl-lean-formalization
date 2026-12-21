import ATL.Encoding.RelationVMSize

namespace ATL.Encoding.Listed.Relation.VM
open RelationCheck

variable {q r p B : Nat} (X : Table q p) (Y : Table r p) (back : Bool)

theorem roundsSize (n : Nat) :
    (rounds X Y back n).length ≤ duration X Y back n := by
  induction n with
  | zero =>
    rw [rounds,duration,Nat.zero_mul,Nat.add_zero]
    exact stageSize ..
  | succ n ih =>
    rw [rounds,List.length_append,duration,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add ih (stageSize ..)

theorem programSize (s : Fin q) (t : Fin r) :
    (program X Y back s t).length ≤ time X Y back s t := by
  have h := roundsSize X Y back (q*r)
  rw [program,List.length_append,List.length_cons,putHeader_length,time]
  simp only [List.length_nil]
  omega

def budget (B : Nat) := stageCost B + B*B*stageCost B + (2*(B*B)+3)+1

theorem upper (hq : q ≤ B) (hr : r ≤ B) (hp : p ≤ B)
    (hx : ∀ s, Fits (X.menu s) B) (hy : ∀ t, Fits (Y.menu t) B) (s : Fin q) (t : Fin r) :
    time X Y back s t ≤ budget B := by
  have c := Nat.mul_le_mul hq hr
  have a : startTime X Y ≤ stageCost B := by
    apply stageBound _ _ _ (fun i => nomatch i) (Nat.zero_le _) (by simpa [seed])
    intro x e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact initBound X Y hp i
  have b : cycleTime X Y back ≤ stageCost B := by
    apply stageBound _ _ _ (fun i => Nat.lt_of_lt_of_le (range i) c) c (by simpa [sweep])
    intro x e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact cellBound X Y back hx hy i
  have := Nat.mul_le_mul c b
  have := range (s,t)
  unfold time duration budget
  omega

end ATL.Encoding.Listed.Relation.VM
