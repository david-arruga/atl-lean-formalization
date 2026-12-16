import ATL.Complexity.NextCode

/-! Simulate the single-direction index. Splitting reset and equality
tests costs at most two instructions per old transition. Scratch words
with no live value need no clearing. The two base registers survive. -/
namespace ATL.Complexity.IndexSimulation
open WordISA NextCode WordPath

def encode (m : Mem) (s : IndexKernel.State) (f : File) : Config :=
  let w := {m with rows := s.rows}
  match s.pc with
  | .reset i => ⟨.reset,{f with i := i},w⟩
  | .zeroHead i => ⟨.zeroHead,{f with i := i},w⟩
  | .zeroDegree i => ⟨.zeroDegree,{f with i := i},w⟩
  | .test j => ⟨.test,{f with j := j},w⟩
  | .advance j => ⟨.advance,{f with j := j},w⟩
  | .key j => ⟨.key,{f with j := j},w⟩
  | .value j u => ⟨.value,{f with j := j,u := u},w⟩
  | .oldHead j u v => ⟨.oldHead,{f with j := j,u := u,v := v},w⟩
  | .saveLink j u v h => ⟨.saveLink,{f with j := j,u := u,v := v,h := h},w⟩
  | .saveItem j u v => ⟨.saveItem,{f with j := j,u := u,v := v},w⟩
  | .setHead j u => ⟨.setHead,{f with j := j,u := u},w⟩
  | .degree j u => ⟨.degree,{f with j := j,u := u},w⟩
  | .increase j u h => ⟨.increase,{f with j := j,u := u,h := h},w⟩
  | .setDegree j u h => ⟨.setDegree,{f with j := j,u := u,h := h},w⟩
  | .done => ⟨.indexed,f,w⟩

def Same (f g : File) := g.src = f.src ∧ g.dst = f.dst

variable (a : Args) (m : Mem) {B : Nat}
local notation "M" => IndexKernel.machine m.input a.e

theorem single (s : IndexKernel.State) (f : File) (one : 1 ≤ B)
    (live : (M).halt s = false) (ok : (M).legal B s) :
    ∃ n ≤ 2, ∃ g, Same f g ∧ Path (cpu a) B (encode m s f) n
      (encode m ((M).tick s) g) := by
  obtain ⟨p,r⟩ := s
  cases p with
  | done => contradiction
  | reset i =>
    change i ≤ B at ok
    cases i with
    | zero =>
      exact ⟨2,by decide,{f with i := 0},⟨rfl,rfl⟩,.step rfl ⟨Nat.zero_le _,Nat.zero_le _⟩
        (.step rfl ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ (.refl _))⟩
    | succ i =>
      exact ⟨2,by decide,f,⟨rfl,rfl⟩,.step rfl ⟨Nat.zero_le _,ok⟩
        (.step rfl ⟨ok,one,show i ≤ B by omega⟩ (.refl _))⟩
  | test j =>
    change j ≤ B ∧ a.e ≤ B at ok
    let g := {f with j := j}
    let w := {m with rows := r}
    have p : (cpu a).tick (encode m ⟨.test j,r⟩ f) =
        ⟨if j < a.e then .advance else .second,g,w⟩ := rfl
    have q : (cpu a).tick ⟨.second,g,w⟩ =
        ⟨if a.e < j then .advance else .indexed,g,w⟩ := rfl
    have t : (M).tick ⟨.test j,r⟩ = ⟨if j = a.e then .done else .advance j,r⟩ := rfl
    rw [t]
    by_cases h : j < a.e
    · refine ⟨1,by decide,f,⟨rfl,rfl⟩,.step rfl ok ?_⟩
      rw [p,if_pos h,if_neg (Nat.ne_of_lt h)]
      exact .refl _
    · refine ⟨2,by decide,g,⟨rfl,rfl⟩,.step rfl ok ?_⟩
      rw [p,if_neg h]
      refine .step rfl ⟨ok.2,ok.1⟩ ?_
      rw [q]
      by_cases e : j = a.e
      · rw [if_neg (show ¬a.e < j by omega),if_pos e]; exact .refl _
      · rw [if_pos (show a.e < j by omega),if_neg e]; exact .refl _
  | advance j =>
    change j+1 ≤ B at ok
    exact ⟨1,by decide,f,⟨rfl,rfl⟩,.step rfl ⟨show j ≤ B by omega,one,ok⟩ (.refl _)⟩
  | increase j u h =>
    change h+1 ≤ B at ok
    exact ⟨1,by decide,f,⟨rfl,rfl⟩,.step rfl ⟨show h ≤ B by omega,one,ok⟩ (.refl _)⟩
  | zeroHead i | zeroDegree i =>
    exact ⟨1,by decide,f,⟨rfl,rfl⟩,.step rfl ⟨ok,Nat.zero_le _⟩ (.refl _)⟩
  | saveLink j u v h =>
    exact ⟨1,by decide,{f with h := h},⟨rfl,rfl⟩,.step rfl ok (.refl _)⟩
  | saveItem j u v =>
    exact ⟨1,by decide,{f with v := v},⟨rfl,rfl⟩,.step rfl ok (.refl _)⟩
  | setDegree j u h =>
    exact ⟨1,by decide,{f with u := u,h := h},⟨rfl,rfl⟩,.step rfl ok (.refl _)⟩
  | key _ | value _ _ | oldHead _ _ _ | setHead _ _ | degree _ _ =>
    exact ⟨1,by decide,f,⟨rfl,rfl⟩,.step rfl ok (.refl _)⟩

end ATL.Complexity.IndexSimulation
