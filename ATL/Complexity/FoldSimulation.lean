import ATL.Complexity.NextOperand

/-! Each abstract live-link reduction expands into at most seven
instructions, including the null test and the next-link read. -/
namespace ATL.Complexity.FoldSimulation
open WordISA NextCode WordPath NextOperand
variable (a : Args) (m : Mem) (all : Bool) (t : Fin a.n → Bool)
  {B : Nat}

def encode (s : WordFold.State) (f : File) : Config :=
  match s.pc with
  | .start i => ⟨.init all,{f with i := i},m⟩
  | .test j => ⟨.check all,{f with j := j,v := s.bit.toNat},m⟩
  | .done => ⟨.ret all,{f with v := s.bit.toNat},m⟩

def Aligned (s : WordFold.State) (f : File) :=
  ∀ i, s.pc = .start i → f.i = i

local notation "M" => WordFold.machine m.rows t all

theorem single (one : 1 ≤ B) (s : WordFold.State) (f : File)
    (room : f.src+a.q ≤ B) (read : Reads a m all t f.src) (align : Aligned s f)
    (live : (M).halt s = false) (ok : (M).legal B s) :
    ∃ n ≤ 7, ∃ g, Keep f g ∧ Aligned ((M).tick s) g ∧
      Path (cpu a) B (encode m all s f) n (encode m all ((M).tick s) g) := by
  obtain ⟨pc,v⟩ := s
  cases pc with
  | done => contradiction
  | start i =>
    have e := align i rfl
    change i < a.n ∧ a.n ≤ B ∧ m.rows.head i ≤ B at ok
    refine ⟨2,by decide,{f with i := i},⟨e.symm,rfl,rfl⟩,by intro j h; contradiction,?_⟩
    cases all
    · exact .step rfl ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
        (.step rfl ⟨show i ≤ B by omega,ok.2.2⟩ (.refl _))
    · exact .step rfl ⟨one,Nat.zero_le _,one⟩
        (.step rfl ⟨show i ≤ B by omega,ok.2.2⟩ (.refl _))
  | test j =>
    cases j with
    | zero =>
      exact ⟨1,by decide,{f with j := 0},⟨rfl,rfl,rfl⟩,by intro i h; contradiction,
        .step rfl ⟨Nat.zero_le _,Nat.zero_le _⟩ (.refl _)⟩
    | succ j =>
      change j+1 ≤ B ∧ m.rows.link (j+1) ≤ B ∧ m.rows.item (j+1) < a.n ∧ a.n ≤ B at ok
      let x : Fin a.n := ⟨_,ok.2.2.1⟩
      let z := {f with j := j+1,v := v.toNat}
      obtain ⟨n,l,u,p⟩ := NextOperand.load a m all t z one ok.2.2.2 room read x
      let g := {f with u := u,h := (t x).toNat}
      have q := NextOperand.combine a m all g one v (t x) (j+1) ok.1 ok.2.1
      refine ⟨n+2+1+1,by omega,g,⟨rfl,rfl,rfl⟩,by intro i h; contradiction,?_⟩
      have e : CounterKernel.extend t (m.rows.item (j+1)) = t x := by
        rw [CounterKernel.extend,dif_pos ok.2.2.1]
      refine .step rfl ⟨Nat.zero_le _,ok.1⟩
        (.step rfl ⟨ok.1,show m.rows.item (j+1) ≤ B by omega⟩ ?_)
      have y : (M).tick ⟨.test (j+1),v⟩ = ⟨.test (m.rows.link (j+1)),
          WordFold.combine all v (t x)⟩ := by rw [← e]; rfl
      rw [y]
      exact join p q

end ATL.Complexity.FoldSimulation
