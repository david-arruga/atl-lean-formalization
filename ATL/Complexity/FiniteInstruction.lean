import ATL.Complexity.FinitePorts

/-! Single-step simulation on nine finite banks. Register bounds
are inherited from the source trace via WordISA.registers. -/
namespace ATL.Complexity.FiniteInstruction
open WordISA FinitePorts WordPath

structure Config (α : Type) (B : Nat) where
  pc : α
  f : File
  mem : Store B

variable {α : Type} {B : Nat} (a : Args) (code : α → Ins α)

def project (B : Nat) (s : State α) : Config α B := ⟨s.pc,s.f,restrict B s.m⟩

def step (s : Config α B) : Config α B :=
  let v := val a s.f
  match code s.pc with
  | .jump n => ⟨n,s.f,s.mem⟩
  | .lt x y t e => ⟨if v x < v y then t else e,s.f,s.mem⟩
  | .calc r o x y n => ⟨n,s.f.set r (eval o (v x) (v y)),s.mem⟩
  | .load r p j n => ⟨n,s.f.set r (s.mem p (clip B (v j))).val,s.mem⟩
  | .save p j x n => ⟨n,s.f,write s.mem p (clip B (v j)) (clip B (v x))⟩
  | .stop => s

theorem single (s : State α) (h : WordISA.legal a code B s) :
    step a code (project B s) = project B (WordISA.tick a code s) := by
  simp only [step,project,WordISA.tick,WordISA.legal] at *
  cases e : code s.pc <;> rw [e] at h <;> simp only at h ⊢ <;> try rfl
  · rename_i r p j n
    rw [load s.m p h.1 h.2]
  · rename_i p j x n
    rw [store s.m p h.1]

theorem trace {n : Nat} {s z : State α}
    (h : Path (WordISA.machine a code) B s n z) :
    iterate (step a code) n (project B s) = project B z := by
  induction h with
  | refl => rfl
  | step live ok _ ih => rw [iterate,single a code _ ok]; exact ih

theorem bounded {n : Nat} {s z : State α}
    (h : Path (WordISA.machine a code) B s n z) (init : Fits B s.f) :
    Fits B (iterate (step a code) n (project B s)).f := by
  rw [trace a code h]
  exact registers a code h init

end ATL.Complexity.FiniteInstruction
