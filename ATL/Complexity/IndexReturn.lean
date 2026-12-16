import ATL.Complexity.NextAnswer

/-! Give the existing forward-index instruction sequence its own
return boundary. A simulated kernel step takes at most two ticks
and cannot reach that boundary before its last tick. -/
namespace ATL.Complexity.IndexReturn
open WordISA NextCode WordPath IndexSimulation

variable (a : Args) (m : Mem) {B : Nat}

def returned : PC → Bool
  | .indexed => true
  | _ => false

def unitCPU : Machine Config :=
  {cpu a with halt := fun s => returned s.pc}

theorem early (s : IndexKernel.State) (f : File)
    (live : (IndexKernel.machine m.input a.e).halt s = false) :
    (unitCPU a).halt (encode m s f) = false ∧
    (unitCPU a).halt ((cpu a).tick (encode m s f)) = false := by
  obtain ⟨p,r⟩ := s
  cases p with
  | done => contradiction
  | reset i =>
    change false = false ∧ returned (if 0 < i then .dec else .first) = false
    split <;> exact ⟨rfl,rfl⟩
  | test j =>
    change false = false ∧ returned (if j < a.e then .advance else .second) = false
    split <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem short {s t : Config} {n : Nat} (p : Path (cpu a) B s n t) (l : n ≤ 2)
    (h : (unitCPU a).halt s = false ∧ (unitCPU a).halt ((cpu a).tick s) = false) :
    Path (unitCPU a) B s n t := by
  cases p with
  | refl => exact .refl _
  | step _ ok q =>
    refine .step h.1 ok ?_
    cases q with
    | refl => exact .refl _
    | step _ ok r =>
      refine .step h.2 ok ?_
      cases r with
      | refl => exact .refl _
      | step => omega

theorem path {s t : IndexKernel.State} {d : Nat}
    (p : Path (IndexKernel.machine m.input a.e) B s d t) (one : 1 ≤ B) (f : File) :
    ∃ n ≤ 2*d, ∃ g, Same f g ∧ Path (unitCPU a) B (encode m s f) n (encode m t g) := by
  induction p generalizing f with
  | refl => exact ⟨0,by omega,f,⟨rfl,rfl⟩,.refl _⟩
  | step live ok _ ih =>
    obtain ⟨k,l,g,e,u⟩ := single a m _ f one live ok
    obtain ⟨n,h,z,b,v⟩ := ih g
    exact ⟨k+n,by omega,z,⟨b.1.trans e.1,b.2.trans e.2⟩,
      join (short a u l (early a m _ f live)) v⟩

end ATL.Complexity.IndexReturn
