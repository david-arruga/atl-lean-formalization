import ATL.Complexity.TemporalPorts

/-! Project one mark per original state to the fresh result row.
The responder reaches violations, so the copy complements
the completed responder marks for safety alone. -/
namespace ATL.Complexity.TemporalCopy
open WordISA WordPath IndexMemory TemporalPorts
variable (a : Args) (m : Mem) (player : Bool) {B : Nat}

theorem flipStep (f : File) (x : Bool) (o : 1 ≤ B) :
    Path (cpu a player) B ⟨.flip,{f with h := x.toNat},m⟩ 1
      ⟨.offset,{f with h := x.toNat,v := (flip player x).toNat},m⟩ := by
  have b := NextOperand.bit x o
  have c := NextOperand.bit (flip player x) o
  cases player <;> cases x <;> first
    | exact .step rfl ⟨o,b,c⟩ (.refl _)
    | exact .step rfl ⟨Nat.zero_le _,b,c⟩ (.refl _)

theorem single (f : File) (h : Valid a m player B)
    (lt : f.i < a.q) (dst : f.dst = dest a) (x : Bool) (val : m.tmp f.i = x.toNat) :
    let b := put m.bits (dest a+f.i) (flip player x).toNat
    ∃ g, g.i = f.i+1 ∧ g.j = f.j ∧ g.dst = f.dst ∧
      Path (cpu a player) B ⟨.test,f,m⟩ 6 ⟨.test,g,{m with bits := b}⟩ := by
  have sp := h.space
  have o := one a m player h
  have i : f.i ≤ B := by omega
  have d : f.dst ≤ B := by omega
  have addr : f.dst+f.i ≤ B := by omega
  have e : (cpu a player).tick ⟨.test,f,m⟩ = ⟨.mark,f,m⟩ := by
    change (⟨if f.i < a.q then PC.mark else PC.install,f,m⟩ : Config) = _
    rw [if_pos lt]
  have pre : Path (cpu a player) B ⟨.test,f,m⟩ 2 ⟨.flip,{f with h := x.toNat},m⟩ := by
    rw [← val]
    refine .step rfl ⟨i,show a.q ≤ B by omega⟩ ?_
    rw [e]
    exact .step rfl ⟨i,Nat.le_trans (Nat.le_of_eq val) (NextOperand.bit x o)⟩ (.refl _)
  dsimp only
  rw [← dst]
  refine ⟨{f with i := f.i+1,h := x.toNat,v := (flip player x).toNat,u := f.dst+f.i},
    rfl,rfl,rfl,join (n := 2+1) (m := 3) (join pre (flipStep a m player f x o)) ?_⟩
  exact .step rfl ⟨d,i,addr⟩ (.step rfl ⟨addr,NextOperand.bit _ o⟩
    (.step rfl ⟨i,o,show f.i+1 ≤ B by omega⟩ (.refl _)))

variable (t : Fin a.q → Bool)

def Matches := ∀ i : Fin a.q, m.tmp i.val = (t i).toNat

theorem loop (h : Valid a m player B) (ok : Matches a m t) (n : Nat) (hn : n ≤ a.q) :
    ∃ (f : File) (b : Bank), f.i = n ∧ f.j = slot a player ∧ f.dst = dest a ∧
      (∀ i : Fin a.q, i.val < n → b (dest a+i.val) = (flip player (t i)).toNat) ∧
      NextSweep.Frame m.bits b (dest a) (dest a+n) ∧
      Path (cpu a player) B ⟨.first,regs a m player,m⟩ (6*n+1)
        ⟨.test,f,{m with bits := b}⟩ := by
  induction n with
  | zero =>
    exact ⟨regs a m player,m.bits,rfl,rfl,rfl,by simp,fun _ _ => rfl,
      .step rfl ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ (.refl _)⟩
  | succ n ih =>
    obtain ⟨f,b,k,j,d,r,o,p⟩ := ih (by omega)
    let i : Fin a.q := ⟨n,hn⟩
    have e : m.tmp f.i = (t i).toNat := by rw [k]; exact ok i
    obtain ⟨g,u,v,z,s⟩ := single a {m with bits := b} player f
      ⟨h.live,h.depth,h.row,h.cap,h.room,h.ref,h.space⟩ (by omega) d (t i) e
    rw [show 6*(n+1)+1 = 6*n+1+6 by omega]
    refine ⟨g,_,by omega,v.trans j,z.trans d,?_,?_,join p s⟩
    · intro y l
      rw [put,k]
      by_cases a' : y.val = n
      · rw [if_pos (by omega),show y = i from Fin.ext a']
      · rw [if_neg (by omega)]
        exact r _ (by omega)
    · intro y l
      rw [put,if_neg (by omega)]
      exact o y (by omega)

end ATL.Complexity.TemporalCopy
