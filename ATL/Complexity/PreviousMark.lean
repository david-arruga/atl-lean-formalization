import ATL.Complexity.BitTrack

/-! Strict predecessor on the indexed tape. The initial move skips
the current instruction. A blank delimiter returns false at its own cell. -/
namespace ATL.Complexity.PreviousMark
open TickPath DecisionLink BitTrack

def machine : Machine 4 21 where
  start := 0
  answer p := if p == 2 then some true else if p == 3 then some false else none
  transition p x :=
    if p == 0 then ⟨1,x,.left⟩
    else if (read x).1 then ⟨2,x,.stay⟩
    else if (read x).2 = .blank then ⟨3,x,.stay⟩ else ⟨1,x,.left⟩

def skip (x : Symbol 21) := (read x).1 = false ∧ (read x).2 ≠ .blank
def endpoint (b : Bool) (x : Symbol 21) :=
  (read x).1 = b ∧ (b = false → (read x).2 = .blank)

variable (s : Tape 21)

theorem move (i : Int) (p q : Fin 4) (m : Motion)
    (live : machine.answer p = none)
    (cmd : machine.transition p (s i) = ⟨q,s i,m⟩) :
    Path machine ⟨p,i,s⟩ 1 ⟨q,i+m.offset,s⟩ := by
  have e : machine.tick ⟨p,i,s⟩ = ⟨q,i+m.offset,s⟩ := by
    simp [Machine.tick,live,cmd]
    funext j
    split <;> simp_all
  rw [← e]
  exact TickPath.step live

theorem sweep (j : Int) (n : Nat)
    (gap : ∀ i, j < i → i ≤ j+n → skip (s i)) :
    Path machine ⟨1,j+n,s⟩ n ⟨1,j,s⟩ := by
  induction n with
  | zero => simp; exact .refl _
  | succ n ih =>
    obtain ⟨a,b⟩ := gap (j+(n+1 : Nat)) (by omega) (by omega)
    have h := move s (j+(n+1 : Nat)) 1 1 .left rfl (by
      simp only [machine,a,if_neg b]; simp)
    rw [show j+((n+1 : Nat) : Int)+Motion.left.offset = j+n by
      simp [Motion.offset]; omega] at h
    rw [Nat.add_comm n 1]
    exact join (by simpa [Nat.add_comm] using h) (ih (fun i l u => gap i l (by omega)))

theorem seek (i j : Int) (b : Bool) (lt : j < i) (endAt : endpoint b (s j))
    (gap : ∀ k, j < k → k < i → skip (s k)) :
    Call machine i s ((i-j).toNat+1) b j s := by
  let n := (i-j-1).toNat
  have a := move s i 0 1 .left rfl rfl
  rw [show i+Motion.left.offset = j+n by simp [Motion.offset,n]; omega] at a
  have z := join a (sweep s j n (fun k l u => gap k l (by unfold n at u; omega)))
  have f := move s j 1 (if b then 2 else 3) .stay rfl (by
    obtain ⟨h,g⟩ := endAt
    cases b <;> simp_all [machine])
  rw [show j+Motion.stay.offset = j by simp [Motion.offset]] at f
  rw [show (i-j).toNat+1 = 1+n+1 by unfold n; omega]
  exact ⟨_,join z f,by cases b <;> rfl⟩

end ATL.Complexity.PreviousMark
