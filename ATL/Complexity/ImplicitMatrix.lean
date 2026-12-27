import ATL.Complexity.ImplicitProfile

/-! Indexed two-block matrix for the guarded predecessor problem.
Each requested action is read from the selected word by a fresh
scan. The bound includes losing profiles and arbitrary word pairs.
Guard constants and menu bounds are indexed words. -/
namespace ATL.Complexity.Implicit
open Encoding Guarded ATSPromise
variable {k p q : Nat}

def fetch : Word → Nat → Bill Nat
  | [], _ => ⟨0,2⟩
  | true::z, 0 =>
    let t := fetch z 0
    ⟨t.out+1,t.cost+4⟩
  | false::_, 0 => ⟨0,3⟩
  | true::z, i+1 =>
    let t := fetch z (i+1)
    ⟨t.out,t.cost+3⟩
  | false::z, i+1 =>
    let t := fetch z i
    ⟨t.out,t.cost+4⟩

theorem scan (z : Word) (i : Nat) :
    (fetch z i).out = Guess.value z i ∧ (fetch z i).cost ≤ 4*z.length+3 := by
  induction z generalizing i with
  | nil => simp [fetch,Guess.value]
  | cons b z ih =>
    have := (ih 0).2
    have := (ih i).2
    have t := (ih (i-1)).2
    cases b <;> cases i <;> simp only [fetch,Guess.value,List.length_cons, (ih _).1] <;>
      simp only [true_and] <;> simp at t <;> omega

variable (r : Guarded.Row k p q) (c : Fin k → Bool) (u : Fin q → Bool) (z v : Word)

def read (i : Fin k) : Bill Nat :=
  let t := fetch (if c i then z else v) i.val
  ⟨if t.out < (r.menus i).val then t.out else 0,t.cost+6⟩

theorem lookup (i : Fin k) :
    (read r c z v i).out = values (merge c (profile r.menus z) (profile r.menus v)) i := by
  cases h : c i <;> simp [read,h,(scan ..).1,values,merge,profile,action] <;> split <;> simp_all

def matrix : Bill Bool :=
  let f := read r c z v
  let a := batch f
  let t := ToExplicit.run r.program (fun i => a.out[i.val]?.getD 0)
  ⟨u t.out,a.cost+(k+1)*t.cost+3⟩

theorem result :
    (matrix r c u z v).out = u (r.program.run (merge c (profile r.menus z) (profile r.menus v))) := by
  have g : (fun i : Fin k => (batch (read r c z v)).out[i.val]?.getD 0) =
      values (merge c (profile r.menus z) (profile r.menus v)) := by
    funext i
    simp [batch_out,lookup]
  simp only [matrix,g,ToExplicit.run_out,Program.run]

theorem clock :
    (matrix r c u z v).cost ≤ (4*(z.length+v.length)+13)*k +
      (k+1)*(3*r.program.size)+5 := by
  have b := sum_constant (fun i => (read r c z v i).cost) (4*(z.length+v.length)+9) (by
    intro i
    simp only [read]
    split <;> have := (scan z i.val).2 <;> have := (scan v i.val).2 <;> omega)
  have h := Nat.mul_le_mul_left (k+1) (ToExplicit.run_le r.program
    (fun i => (batch (read r c z v)).out[i.val]?.getD 0))
  simp only [matrix,batch_cost,Nat.add_mul] at b h ⊢
  omega

end ATL.Complexity.Implicit
