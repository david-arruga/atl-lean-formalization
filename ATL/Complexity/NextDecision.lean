import ATL.Complexity.RegionTime

/-! A total one-tape decider for arbitrary Boolean combinations and
nesting of strategic X on canonical explicit games. G and U are rejected. -/
namespace ATL.Complexity.NextDecision
open Encoding Instructions IndexedDecision RegionDispatch RegionDriver RegionPass

variable {k p : Nat}
def fragment : InputFormula k p → Bool
  | .atom _ => true
  | .neg f | .next _ f => fragment f
  | .disj f g => fragment f && fragment g
  | _ => false

def allowed : Op k p → Bool
  | .always _ | .until _ => false
  | _ => true

def policy : Policy := fun _ => allowed
def language (w : Word) : Prop :=
  ∃ x, w = encodeGame x ∧ fragment x.formula = true ∧
    x.game.toModel.Satisfies x.formula.decode x.start

theorem syntax_iff (f : InputFormula k p) :
    (code f).reverse.all allowed = fragment f := by
  induction f <;> simp_all [code,fragment,allowed,Bool.and_comm]

theorem correct (w : Word) : answer policy w = true ↔ language w := by
  rw [semantic]
  simp only [language,supported,policy,syntax_iff]

abbrev control := extend .next fallback RegionNext.machine
abbrev machine := RegionDecision.machine control
abbrev time := RegionTime.time 81 4

variable (x : GameInput)
local notation "N" => List.length (encodeGame x)
theorem nextStep (c : Vector Bool x.players.val) :
    Step RegionNext.machine x (.next c) true (80*(N+2)^4) := by
  intro i site w e st out room g
  cases st with
  | nil => contradiction
  | cons r st =>
    cases g
    obtain ⟨t,l,a⟩ := RegionNext.call x i r st c (.inl ⟨site,w,e⟩) (by simp at room; omega)
    exact ⟨t,Nat.le_trans l (RegionNext.quartic N),a⟩

theorem steps : Local control x (policy x) (81*(N+2)^4) := by
  have a : 2^4 ≤ (N+2)^4 := Nat.pow_le_pow_left (by omega) _
  have g : (N+2)^3 ≤ (N+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  intro o
  cases o with
  | next c => exact hit (tag := .next) rfl (nextStep x c) (by omega)
  | _ => exact miss (tag := .next) rfl (old x _) (by omega)

theorem decides (w : Word) :
    ∃ t ≤ time w.length, ∃ b, machine.FirstHalt w t b ∧ (b = true ↔ language w) := by
  obtain ⟨t,l,p⟩ := RegionDecision.total (B := fun m => 81*(m+2)^4) (P := policy) steps w
  exact ⟨t,l,_,p,correct w⟩

theorem sextic (m : Nat) : time m ≤ (224*3^6+81+25)*(m+2)^6 :=
  RegionTime.bound 81 4 m

theorem membership : InP language :=
  RegionTime.membership (P := policy) 81 4 steps language correct

end ATL.Complexity.NextDecision
