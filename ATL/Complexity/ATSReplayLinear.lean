import ATL.Complexity.ATSReplayRawFast
import ATL.Complexity.ATSReplayDeadline

/-! Reject early when the raw length cannot support the generated powers.
No completed successful packet is lost. No malformed packet can acquire
a positive answer by being cut off. -/
namespace ATL.Complexity.ATSOracleTape.Raw
open Encoding ATSStack

def FastOutput {d : Nat} (v : Option Packet) (y : Program.Limited (Control d) Track) :=
  match v with
  | none => (program d).limit.answer y.control = some false
  | some x => (program d).limit.answer y.control = some true ∧
      y.stacks (some .word) = x.word ∧ y.stacks (some .prior) = x.prior ∧
      y.stacks (some .cert) = x.cert ∧
      y.stacks (some .fuel) = List.replicate ((x.word.length+2)^d) true

theorem linear (d : Nat) (u : Word) :
    ∃ y, (program d).limit.Path ((program d).limit.initial u) (17*(u.length+1)) y ∧
      FastOutput (read (d+1) u) y := by
  obtain ⟨y,h,f⟩ := (program d).limited_run u
  rw [← Program.runFrom_initial] at f
  refine ⟨y,h,?_⟩
  cases e : read (d+1) u with
  | none =>
    have g := decoded d u
    rw [e] at g
    obtain ⟨x,p,r⟩ := g
    change (program d).answer x.control = some false at r
    rw [Program.Captures] at f
    split at f
    · exact f
    · rename_i b eq
      have q := (program d).same_answer p r
        (t:=_) (u:=17*u.length+16) ⟨_,Nat.le_refl _,rfl⟩ eq
      rw [← q] at f
      exact f.1
  | some x =>
    obtain ⟨z,p,r⟩ := good d u x e
    unfold Output at r
    obtain ⟨yes,w,v,c,t⟩ := r
    rw [(program d).stable p yes (by omega),Program.Captures,yes] at f
    exact ⟨f.1,(f.2 _).trans w,(f.2 _).trans v,(f.2 _).trans c,(f.2 _).trans t⟩

end ATL.Complexity.ATSOracleTape.Raw
