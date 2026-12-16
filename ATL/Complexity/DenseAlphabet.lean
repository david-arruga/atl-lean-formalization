import ATL.Complexity.DenseLinear

/-! Eager conversion cannot be hidden behind a signature-independent
constant. Vary only the declared alphabet for any prescribed sizes. -/
namespace ATL.Complexity.DenseAlphabet
open Encoding WordPath SharedTable ATLBound
open PrefixImage (Image)
open IndexMemory (Bank)
open PrefixBuildTrace (strategic)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
variable (t : MenuBanks.Table) (old : Image) (u : IndexKernel.Input)
  (scratch ids bits out : Bank)
local notation "D" => TreeDriver.Data.mk (dense x) u ids bits out
local notation "B" => LabelSchedule.limit K Q P M f.decode.nodeCount
local notation "T" => strategic (Instructions.code f)
open MenuForced (unitMenus one)

theorem early (j : Nat) (lt : j < LabelConvert.cost Q P) :
    LabelBoot.run D (.dense t) old f scratch j = none := by
  have p := PathEmbedding.liftPath (LabelBoot.conversion D (.dense t) old f (Nat.le_refl _))
    (LabelConvert.path (dense x).labels scratch)
  have h := MenuSeparation.early p lt
  unfold LabelBoot.run
  split
  · rename_i eq
    rw [eq] at h
    contradiction
  · rfl

def chain (p : Nat) : Nat → InputFormula 1 (p+1)
  | 0 => .atom ⟨0,Nat.succ_pos p⟩
  | n+1 => .neg (chain p n)

def loops (p q n : Nat) : GameInput :=
  ⟨⟨1,by decide⟩,⟨p+1,by omega⟩,⟨q+1,by omega⟩,⟨0,Nat.succ_pos q⟩,
    fun s => ⟨Vector.replicate (p+1) true,unitMenus 1,fun _ => s⟩,chain p n⟩

theorem size (p n : Nat) : (chain p n).decode.nodeCount = n+1 := by
  induction n <;> simp [chain,InputFormula.decode,Formula.nodeCount, *]

theorem profiles (p q n : Nat) : (loops p q n).game.transitionCount = q+1 := by
  rw [GameBounds.count_eq]
  change ((List.finRange (q+1)).map fun _ => entries (unitMenus 1)).sum = q+1
  rw [one]
  have h (ss : List (Fin (q+1))) : (ss.map fun _ => 1 : List Nat).sum = ss.length := by
    induction ss <;> simp [*,Nat.add_comm]
  rw [h,List.length_finRange]

theorem exceeds (c q n : Nat) :
    ∃ y : GameInput, y.players.val = 1 ∧ y.game.transitionCount = q+1 ∧
      y.formula.decode.nodeCount = n+1 ∧
      ∀ (table : MenuBanks.Table) (image : Image) (a : IndexKernel.Input) (z i j o : Bank)
        (clock : Nat), clock ≤ c*y.game.transitionCount*y.formula.decode.nodeCount →
        LabelBoot.run ⟨dense y,a,i,j,o⟩ (.dense table) image y.formula z clock = none := by
  let p := c*(q+1)*(n+1)
  refine ⟨loops p q n,rfl,profiles ..,size p n,?_⟩
  intro table image a z i j o clock h
  apply early
  rw [profiles,show (loops p q n).formula.decode.nodeCount = n+1 from size p n] at h
  change clock ≤ p at h
  change clock < (q+1)*(5*(p+1)+3)+1
  rw [Nat.succ_mul]
  omega

end ATL.Complexity.DenseAlphabet
