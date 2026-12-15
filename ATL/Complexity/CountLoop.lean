import ATL.Complexity.CountItem

/-! A round advances one field. The cap bounds the original word and
includes the unprocessed suffix even on the rejecting branch. -/
namespace ATL.Complexity.CountLoop
open Encoding Skip TickPath TapeView WidthControl WidthReturn CountControl

variable {m : Bool} {k d j n : Nat} {g w r : Word}

def cap (m : Bool) (k d j : Nat) (g w : Word) (n : Nat) :=
  (lead m k).length + d + j + g.length + w.length ≤ n

def budget (n : Nat) := 3*n+16

theorem advance (h : cap m k (d+1) j g w n) (ok : CountItem.item m w = some r) :
    ∃ z, w = z ++ r ∧ cap m k d (j+1) (g ++ z) r n ∧
    ∃ t ≤ budget n, Path (machine m) (cursor m k (d+1) j g w) t
      (CountReturn.next m k d (j+1) (g ++ z) r) := by
  obtain ⟨u,b,e,a⟩ := CountItem.success k (d+1) j g ok
  have p := join a (CountReturn.cycle m k d j (g ++ u) b r)
  rw [List.append_assoc g] at p
  refine ⟨u ++ [b],by simp [e],?_,_,?_,p⟩
  all_goals
    unfold cap at h
    rw [e,List.length_append,List.length_cons] at h
    simp only [cap,budget,CountReturn.ticks,List.length_append,List.length_cons,List.length_nil]
    omega

theorem consumed (h : cap m k (d+1) j g w n)
    (ok : many (CountItem.item m) (d+1) w = some r) :
    ∃ z, w = z ++ r ∧ ∃ t ≤ (d+1)*budget n,
      Path (machine m) (cursor m k (d+1) j g w) t
        (view 9 (leftSide m k (d+1+j) 0 (g ++ z)) (suffixCells r)) := by
  induction d generalizing j g w with
  | zero =>
    rw [many,Option.bind_eq_some_iff] at ok
    obtain ⟨u,e,f⟩ := ok
    cases f
    obtain ⟨z,eq,_,t,le,p⟩ := advance h e
    rw [Nat.one_mul,Nat.add_comm 1]
    exact ⟨z,eq,t,le,p⟩
  | succ d ih =>
    rw [many,Option.bind_eq_some_iff] at ok
    obtain ⟨u,e,f⟩ := ok
    obtain ⟨z,eq,next,t,le,p⟩ := advance h e
    obtain ⟨z',eq',t',le',p'⟩ := ih next f
    rw [Nat.succ_mul (d+1),Nat.add_comm ((d+1)*budget n)]
    rw [List.append_assoc,show d+1+(j+1) = d+1+1+j by omega] at p'
    exact ⟨z ++ z',by simp [eq,eq'],t+t',Nat.add_le_add le le',join p p'⟩

theorem rejected (h : cap m k (d+1) j g w n)
    (bad : many (CountItem.item m) (d+1) w = none) :
    ∃ t ≤ (d+1)*budget n, ∃ y,
      Path (machine m) (cursor m k (d+1) j g w) t y ∧
        (machine m).answer y.control = some false := by
  induction d generalizing j g w with
  | zero =>
    rw [many] at bad; dsimp only at bad
    cases e : CountItem.item m w with
    | none =>
      obtain ⟨t,le,y,p,a⟩ := CountItem.failure k 1 j g e
      exact ⟨t,by unfold cap at h; simp [budget]; omega,y,p,a⟩
    | some u => rw [e] at bad; contradiction
  | succ d ih =>
    rw [many] at bad; dsimp only at bad
    cases e : CountItem.item m w with
    | none =>
      obtain ⟨t,le,y,p,a⟩ := CountItem.failure k (d+2) j g e
      rw [Nat.succ_mul (d+1)]
      exact ⟨t,by unfold cap at h; unfold budget; omega,y,p,a⟩
    | some u =>
      rw [e,Option.bind_some] at bad
      obtain ⟨_,_,next,t,le,p⟩ := advance h e
      obtain ⟨t',le',y,p',a⟩ := ih next bad
      rw [Nat.succ_mul (d+1),Nat.add_comm ((d+1)*budget n)]
      exact ⟨t+t',Nat.add_le_add le le',y,join p p',a⟩

end ATL.Complexity.CountLoop
