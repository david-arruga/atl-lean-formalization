import ATL.Complexity.SATGuardLogic

/-! A player traversal with independent rejection and continuation
tests. The latter can stop successfully at the first outsider. -/
namespace ATL.Complexity.SATGuardLoop
open SATGuardTape SATGuardLogic DecisionLink DecisionSeq

def cycle (M K : Test) := DecisionCycle.loop (implies more M).2
  (follow more.2 (follow K.2 (cursor SATGuardIndex.inc)))
def machine (M K : Test) : Test :=
  ⟨_,BooleanLink.machine (fun y _ => y) (cycle M K) (cursor SATGuardIndex.reset)⟩
def charge (n c d : Nat) := 2*price n+c+d+2*n+14
def clock (n c d : Nat) := (n+1)*charge n c d+(2*n+15)

variable {n : Nat}
def check (f g : Fin n → Bool) : List (Fin n) → Bool
  | [] => true
  | a :: xs => f a && (!g a || check f g xs)

variable (owner : Vector Bool n) (ds : List Nat) (m j : Nat)
local notation "S" => state owner ds m j
def Visits (M : Test) (f : Fin n → Bool) (C : Nat) :=
  ∀ a : Fin n, Runs M (S a.val) (f a) C

variable {M K : Test} {f g : Fin n → Bool} {C D : Nat}
theorem run (h : Visits owner ds m j M f C) (k : Visits owner ds m j K g D)
    (xs : List (Fin n)) (i : Nat) (tail : (List.finRange n).drop i = xs)
    (len : i+xs.length = n) :
    ∃ t ≤ (xs.length+1)*charge n C D, ∃ l ≤ n,
      Call (cycle M K) 0 (S i) t (check f g xs) 0 (S l) := by
  induction xs generalizing i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst i
    have d := test owner ds m j n (Nat.le_refl _)
    rw [decide_eq_false (Nat.lt_irrefl _)] at d
    obtain ⟨_,ht,p⟩ := guard (N := M) (u := C) (c := true) d (by simp)
    obtain ⟨_,hu,q⟩ := d
    refine ⟨_,?_,n,Nat.le_refl _,DecisionCycle.done p (fail (follow K.2 (cursor SATGuardIndex.inc)) q)⟩
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul]; unfold charge; omega
  | cons a xs ih =>
    rw [List.length_cons] at len
    have first : (List.finRange n)[i]? = some a := by rw [← List.head?_drop,tail]; rfl
    have eq : a.val = i := by
      obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp first
      rw [← e]; simp
    have rest := congrArg List.tail tail
    rw [List.tail_drop,List.tail_cons] at rest
    have d := test owner ds m j i (by omega)
    rw [decide_eq_true (by omega : i < n)] at d
    have v := h a
    have z := k a
    rw [eq] at v z
    obtain ⟨_,ht,p⟩ := guard d (fun _ => v)
    rw [Bool.not_true,Bool.false_or] at p
    rw [List.length_cons,Nat.succ_mul (xs.length+1),check]
    cases e : f a <;> rw [e] at p
    · exact ⟨_,by unfold charge; omega,i,by omega,DecisionCycle.reject _ p⟩
    obtain ⟨_,hu,q⟩ := d
    obtain ⟨_,hv,r⟩ := z
    cases b : g a <;> rw [b] at r
    · exact ⟨_,by unfold charge; omega,i,by omega,
        DecisionCycle.done p (pass q (fail (cursor SATGuardIndex.inc) r))⟩
    obtain ⟨_,hw,l,hl,path⟩ := ih (i+1) rest (by omega)
    simp only [Bool.true_and,Bool.not_true,Bool.false_or]
    exact ⟨_,by unfold charge at hw ⊢; omega,l,hl,
      DecisionCycle.again p (pass q (pass r (advance owner ds m j i))) path⟩

theorem call (h : Visits owner ds m j M f C) (k : Visits owner ds m j K g D) :
    Runs (machine M K) (S 0) (check f g (List.finRange n)) (clock n C D) := by
  obtain ⟨_,ht,l,hl,p⟩ := run owner ds m j h k (List.finRange n) 0 rfl (by simp)
  rw [List.length_finRange] at ht
  exact ⟨_,by unfold clock; rw [Nat.one_mul]; omega,
    BooleanLink.call (fun y _ => y) p (clear owner ds m j l)⟩

end ATL.Complexity.SATGuardLoop
