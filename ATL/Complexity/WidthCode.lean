import ATL.Complexity.WalkTrace

/-! Scan the directory from zero. Read a radix only for a coalition
member. The last comparison is a separate instruction. -/
namespace ATL.Complexity.WidthCode
open WordISA WordPath
variable {q B : Nat} (d : PrefixMachine.Config q)

inductive PC where
  | test | player | mask | select | radix | scale | advance | done

def code : PC → Ins PC
  | .test => .lt (.reg .i) .top .player .done
  | .player => .load .src .head (.reg .i) .mask
  | .mask => .load .src .link (.reg .src) .select
  | .select => .lt .zero (.reg .src) .radix .advance
  | .radix => .load .dst .degree (.reg .i) .scale
  | .scale => .calc .j .mul (.reg .dst) (.reg .j) .advance
  | .advance => .calc .i .add (.reg .i) .one .test
  | .done => .stop

def cpu := WordISA.machine (WalkCode.args d) code
def memory : Mem := ⟨⟨fun _ => 0,fun _ => 0⟩,WalkCode.ports d,fun _ => 0,fun _ => 0,fun _ => 0⟩
def encode (z : PrefixWidth.Reg) (r : File) : State PC :=
  ⟨.test,{r with i := z.n,j := z.w},memory d⟩
local notation "A" => cpu d

theorem single (z : PrefixWidth.Reg) (r : File) (h : (PrefixWidth.scan d).legal B z) :
    ∃ k ≤ 7, ∃ f, Path A B (encode d z r) k (encode d ((PrefixWidth.scan d).tick z) f) := by
  obtain ⟨l,a,p,t,v,u,w⟩ := h
  have n := Nat.le_trans l a
  have i : z.n ≤ B := by omega
  have o : 1 ≤ B := by omega
  have b := Nat.le_trans (Nat.le_of_lt p) t
  let x := d.dir (z.n+1)
  have m : (d.mask x.player).toNat ≤ B := by cases d.mask x.player <;> simp <;> omega
  let f := {r with i := z.n,j := z.w,src := (d.mask x.player).toNat}
  have front : Path A B (encode d z r) 4
      ⟨if 0 < (d.mask x.player).toNat then .radix else .advance,f,memory d⟩ := by
    refine .step rfl ⟨i,a⟩ ?_
    change Path A B ⟨if z.n < d.height then .player else .done,_,_⟩ _ _
    rw [if_pos l]
    exact .step rfl ⟨i,b⟩ (.step rfl ⟨b,m⟩ (.step rfl ⟨Nat.zero_le _,m⟩ (.refl _)))
  change ∃ k ≤ 7, ∃ g, Path A B (encode d z r) k
    (encode d ⟨z.n+1,(if d.mask x.player then x.radix else 1)*z.w⟩ g)
  cases e : d.mask x.player with
  | false =>
    rw [e,if_neg (by decide : ¬ 0 < false.toNat)] at front
    simp only [Bool.false_eq_true,if_false,Nat.one_mul]
    exact ⟨5,by decide,f,join (m := 1) front (.step rfl ⟨i,o,n⟩ (.refl _))⟩
  | true =>
    rw [e,if_pos (by decide : 0 < true.toNat)] at front
    exact ⟨7,by decide,{f with dst := x.radix},join (m := 3) front
      (.step rfl ⟨i,u⟩ (.step rfl ⟨u,w,v⟩ (.step rfl ⟨i,o,n⟩ (.refl _))))⟩

theorem path {z y : PrefixWidth.Reg} {n : Nat}
    (h : Path (PrefixWidth.scan d) B z n y) (r : File) :
    ∃ k ≤ 7*n, ∃ f, Path A B (encode d z r) k (encode d y f) := by
  induction h generalizing r with
  | refl => exact ⟨0,Nat.zero_le _,r,.refl _⟩
  | @step z y n _ ok _ ih =>
    obtain ⟨a,l,u,w⟩ := single d z r ok
    obtain ⟨b,e,f,p⟩ := ih u
    exact ⟨a+b,by omega,f,join w p⟩

end ATL.Complexity.WidthCode
