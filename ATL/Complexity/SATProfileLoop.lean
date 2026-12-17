import ATL.Complexity.SATProfileWorkspace

/-! Test profiles in increasing index order. On the first failure
the loop stops immediately. A final erasure handles either exit. -/
namespace ATL.Complexity.SATProfileLoop
open SATProfileStrip SATProfileWorkspace DecisionCycle DecisionLink

variable {a q : Nat} (M : Machine q (SATProfileWorkspace.width a))
def check := loop M (onDigits a SATProfileCarry.machine)
def run := DecisionSeq.follow (build a) (BooleanLink.machine (fun y _ => y) (check M)
  (onDigits a SATProfileErase.machine))

def price (w n c : Nat) := c+2*(n*(w+1))+7
def clock (w n c : Nat) := SATProfileBuild.cost n w + ((w+1)^n*price w n c + (2*(n*(w+1))+5))

variable (s : Tape a) (w n c : Nat) (f : List Nat → Bool)
local notation "N" => (w+1)^n
local notation "T" => atIndex s n w

def Visits := ∀ i < N, ∃ t ≤ c,
  Call M 0 (T i) t (f (code w n i)) 0 (T i)

theorem suffix (h : Visits M s w n c f) (xs : List (Fin N)) (k : Nat)
    (tail : (List.finRange N).drop k = xs) (len : k+xs.length = N) (ne : xs ≠ []) :
    ∃ t, t+1 ≤ xs.length*price w n c ∧ ∃ j < N,
      Call (check M) 0 (T k) t (xs.all fun i => f (code w n i.val)) 0 (T j) := by
  induction xs generalizing k with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.length_cons] at len
    have first : (List.finRange N)[k]? = some i := by rw [← List.head?_drop,tail]; rfl
    have eq : i.val = k := by
      obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp first
      rw [← e]; simp
    have lt : k < N := by omega
    obtain ⟨_,ht,p⟩ := h k lt
    rw [List.all_cons,eq,List.length_cons,Nat.succ_mul xs.length]
    cases ans : f (code w n k) <;> rw [ans] at p
    · exact ⟨_,by unfold price; omega,k,lt,reject (onDigits a SATProfileCarry.machine) p⟩
    rw [Bool.true_and]
    obtain ⟨_,hu,q⟩ := advance s n w k lt
    by_cases last : xs = []
    · subst xs
      simp only [List.length_nil] at len
      rw [show k+1 = N by omega,decide_eq_false (Nat.lt_irrefl _),SATProfileWorkspace.wrap] at q
      exact ⟨_,by unfold price; omega,0,by omega,done p q⟩
    have more : k+1 < N := by have := List.length_pos_iff.mpr last; omega
    rw [decide_eq_true more] at q
    have rest := congrArg List.tail tail
    rw [List.tail_drop,List.tail_cons] at rest
    obtain ⟨_,hv,j,hj,path⟩ := ih (k+1) rest (by omega) last
    exact ⟨_,by unfold price at hv ⊢; omega,j,hj,again p q path⟩

theorem call (h : Visits M s w n c f) :
    ∃ t ≤ clock w n c, Call (run M) 0 (start s n w) t
      ((List.finRange N).all fun i => f (code w n i.val)) 0 (start s n w) := by
  have pos : 0 < N := Nat.pow_pos (by omega)
  obtain ⟨_,ht,j,_,p⟩ := suffix M s w n c f h (List.finRange N) 0 rfl
    (by simp) (List.length_pos_iff.mp (by simpa using pos))
  rw [List.length_finRange] at ht
  obtain ⟨_,hu,q⟩ := prepare s n w
  exact ⟨_,by unfold clock; omega,DecisionSeq.pass q
    (BooleanLink.call (fun y _ => y) p (release s n w j))⟩

end ATL.Complexity.SATProfileLoop
