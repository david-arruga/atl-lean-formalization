import ATL.Complexity.ATSReplayRawAnswers

/-! Consume one full presence mask, counting only the initial run of
ones. The remaining fields start at a fixed offset even when trailing
presence bits form a noncanonical pattern. -/
namespace ATL.Complexity.ATSOracleTape.Raw
open Encoding ATSStack
variable {d : Nat}

def resume (seen : Bool) (w u : Word) (l r k : Nat) : Option Packet := do
  let (m,t) ← slice r u
  let i := m.findIdx Bool.not
  if seen then chosen w t (l+r) k
  else if i < r then chosen w t (l+r) (k+i)
  else none

def mode (seen : Bool) : Phase := if seen then .skip else .mask

theorem mask_done (seen : Bool) (w u : Word) (l r k : Nat) :
    Done (scan d (mode seen) w u l r k) (2*(l+r)+r+3) (resume seen w u l r k) := by
  induction r generalizing seen u l k with
  | zero =>
    cases seen with
    | false =>
      simp only [resume,slice_zero,bind,Option.bind_some,Bool.false_eq_true,if_false,
        Nat.not_lt_zero]
      exact reject (by omega) rfl
    | true =>
      simp only [resume,slice_zero,bind,Option.bind_some,if_true,Nat.add_zero]
      apply (answers_done (d:=d) w u [] k l).step
      · apply same; rfl; intro i; cases i <;> rfl
      · simp only [List.length_nil]; omega
  | succ r ih =>
    cases u with
    | nil =>
      simp only [resume,slice_empty,bind,Option.bind_none]
      cases seen <;> exact reject (by omega) rfl
    | cons b u =>
      cases seen with
      | true =>
        have e : resume true w (b::u) l (r+1) k = resume true w u (l+1) r k := by
          simp only [resume,slice_cons,bind,show l+(r+1)=l+1+r by omega]
          cases slice r u <;> rfl
        rw [e]
        apply (ih true u (l+1) k).step
        · apply same; rfl; intro i; cases i <;> rfl
        · omega
      | false =>
        cases b with
        | false =>
          have e : resume false w (false::u) l (r+1) k = resume true w u (l+1) r k := by
            simp only [resume,slice_cons,bind,show l+(r+1)=l+1+r by omega]
            cases slice r u <;> simp [List.findIdx_cons]
          rw [e]
          apply (ih true u (l+1) k).step
          · apply same; rfl; intro i; cases i <;> rfl
          · omega
        | true =>
          have e : resume false w (true::u) l (r+1) k = resume false w u (l+1) r (k+1) := by
            simp only [resume,slice_cons,bind,show l+(r+1)=l+1+r by omega]
            cases slice r u <;> simp [List.findIdx_cons,Nat.add_assoc,Nat.add_comm 1]
          rw [e]
          apply (ih false u (l+1) (k+1)).step
          · apply same; rfl; intro i; cases i <;> rfl
          · omega

theorem masks_done (d : Nat) (w u : Word) :
    Done (scan d .mask w u 0 ((w.length+2)^(d+1)) 0)
      (3*(w.length+2)^(d+1)+3) (masks (d+1) w u) := by
  let p := (w.length+2)^(d+1)
  have e : masks (d+1) w u = resume false w u 0 p 0 := by
    simp only [masks,resume,bind,p,Nat.zero_add,Bool.false_eq_true,if_false]
    cases slice ((w.length+2)^(d+1)) u with
    | none => rfl
    | some x =>
      obtain ⟨m,t⟩ := x
      simp only [Option.bind_some,chosen]
      cases slice ((w.length+2)^(d+1)) t <;> simp
  rw [e,show 3*(w.length+2)^(d+1)+3 = 2*(0+p)+p+3 by dsimp [p]; omega]
  exact mask_done false w u 0 p 0

end ATL.Complexity.ATSOracleTape.Raw
