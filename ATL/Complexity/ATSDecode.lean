import ATL.Complexity.ATSFrame
import ATL.Complexity.ATSTreeBound

/-! MC-011. Read the cached directory first, then the actual typed
syntax tree, insisting on exhaustion. The cost includes unsuccessful
paths. No validity test is hidden in the decoder. -/
namespace ATL.Complexity.ATSDecode
open Encoding Guarded Listed

def finish (x : Wire.Frame) (u : Word) : Bill (Option Listed.Source) :=
  let t := ATSTree.parse x.players.val x.atoms.val u
  let out := match t.out with
    | some (f,[]) => some (⟨x.players,x.atoms,x.states,x.start,x.rows,f⟩ : Listed.Source)
    | _ => none
  ⟨out,t.cost+10⟩

def parse (w : Word) : Bill (Option Listed.Source) :=
  let a := ATSFrame.parse w
  match a.out with
  | none => ⟨none,a.cost+2⟩
  | some (x,u) =>
    let t := finish x u
    ⟨t.out,a.cost+t.cost+2⟩

theorem parse_out (w : Word) : (parse w).out = Wire.decode w := by
  simp only [parse,ATSFrame.parse_out,Wire.decode,Wire.read]
  cases (Wire.frame.run w).1 with
  | none => rfl
  | some v =>
    obtain ⟨x,u⟩ := v
    simp only [finish,ATSTree.parse_out,bind,Option.bind_some]
    cases readTree x.players.val x.atoms.val u with
    | none => rfl
    | some z =>
      obtain ⟨f,r⟩ := z
      cases r <;> rfl

theorem parse_iff (w : Word) (x : Listed.Source) :
    (parse w).out = some x ↔ w = Wire.encode x := by rw [parse_out,Wire.decode_iff]

theorem allowance (w : Word) :
    (parse w).cost ≤ (ATSFrame.parse w).cost + 32*w.length + 44 := by
  dsimp only [parse]
  split
  · dsimp only; omega
  · rename_i x u e
    have a : u.length ≤ w.length := by
      rw [(ATSFrame.parse_iff ..).mp e,List.length_append]
      omega
    have := ATSTree.linear x.players.val x.atoms.val u
    dsimp only [finish]
    omega

theorem sharp (w : Word) :
    (parse w).cost ≤ (5 * indexWidth w.length + 63) * w.length + 46 := by
  have a := allowance w
  have b := ATSFrame.parse_sharp w
  rw [Nat.add_mul] at b ⊢
  omega

theorem parse_cost (w : Word) : (parse w).cost ≤ 84*(w.length+1)^2 := by
  have a := allowance w
  have b := ATSFrame.parse_cost w
  have l : w.length + 1 ≤ (w.length+1)^2 := Nat.le_self_pow (by decide) _
  omega

end ATL.Complexity.ATSDecode
