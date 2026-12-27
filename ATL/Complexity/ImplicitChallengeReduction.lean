import ATL.Complexity.ImplicitChallengeDepth

/-! Both total target languages give the final answer on the same generated word. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

def output (h : p+p ≤ m) (l : Nat) (f : CNF.Form m) (z : 0 < p) :=
  Wire.encode ⟨arena h f z,query m l p⟩

theorem onOutput (h : p+p ≤ m) (l : Nat) (f : CNF.Form m) (z : 0 < p) :
    let w := output h l f z
    let goal := win h f z l p (root ⟨p-1,by omega⟩)
    (Wire.Holds w ↔ goal) ∧ (Cells.Wide.Holds w ↔ goal) := by
  constructor
  · apply (Wire.on_source _).trans
    change (arena h f z).model.Satisfies (query m l p).decode (root ⟨p-1,by omega⟩) ↔ _
    erw [same (S:=Node p) (m:=m)]
    rfl
  · simp only [Cells.Wide.Holds,output,Wire.roundTrip,Option.some.injEq]
    exact ⟨by rintro ⟨_,rfl,u⟩; exact u,fun u => ⟨_,rfl,u⟩⟩

variable {n a d : Nat} {V L : Language} (M : Machine n a)
open ATSVerifier

def writer (s j d : Nat) (w : Word) :=
  let p := (w.length+2)^s
  let k := (w.length+2)^j
  let H := (w.length+2)^ATSSequential.exponent s (j+1) d
  output (by unfold count; omega : p+p ≤ count n a H (p+p+k+k)) (p+p+k)
    (formula M H (p+p+k+k) w) (Nat.pow_pos (by omega))

theorem reduction (dec : M.DecidesWithin (complement V) (fun n => (n+2)^d))
    {s j : Nat} (rep : Sequential.Represents V s j L) (w : Word) :
    (Wire.Holds (writer M s j d w) ↔ L w) ∧ (Cells.Wide.Holds (writer M s j d w) ↔ L w) := by
  let p := (w.length+2)^s
  let k := (w.length+2)^j
  let H := (w.length+2)^ATSSequential.exponent s (j+1) d
  let f := formula M H (p+p+k+k) w
  have z : 0 < p := Nat.pow_pos (by omega)
  have u : p+p ≤ p+p+k := by omega
  have b : p+p+k ≤ count n a H (p+p+k+k) := by unfold count; omega
  obtain ⟨a,g,last⟩ := rep w
  obtain ⟨fit,clock⟩ := horizon s j d w.length
  have e : ∀ r, a r = true ↔ ask u f a r :=
    fun r => (g r).trans (table M dec w fit clock a r).symm
  have t := (depth f z _ u b a e ⟨p-1,by omega⟩ p (by omega)).trans last
  obtain ⟨x,y⟩ := onOutput (Nat.le_trans u b) (p+p+k) f z
  exact ⟨x.trans t,y.trans t⟩

end ATL.Complexity.Implicit.Hard
