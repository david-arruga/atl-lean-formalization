import ATL.Complexity.ATSDecision

/-! MC-011. The reverse translation on the promise of a valid
pointed game with a one-step formula. Parse the actual word and
extract the target bits. No oracle or validity test is used by
the reduction. On malformed or non-atomic inputs choose a fixed
malformed SAT word. No semantic claim is made off the promise. -/
namespace ATL.Complexity.ATSPreWord
open Encoding ATSClauses ATSOnWords
variable (x : Listed.Source)

def dummy : Emit.Tape := ⟨[],1,Nat.zero_le _⟩

def target (a : Fin x.atoms.val) : Vector Bool x.states.val :=
  Vector.ofFn fun i => (x.rows i).labels[a.val]

def extract : Emit.Tape :=
  match x.formula with
  | .next c (.atom a) =>
    Emit.extra (8*x.states.val+8) (ATSService.request x c (target x a) x.start)
  | _ => dummy

def translate (w : Word) : Emit.Tape :=
  let v := ATSDecode.parse w
  Emit.extra (v.cost+8) (match v.out with
    | none => dummy
    | some y => extract y)

theorem encoded : (translate (Listed.Wire.encode x)).out = (extract x).out := by
  simp only [translate,Emit.extra,ATSDecode.parse_out,Listed.Wire.roundTrip]

theorem extract_bound :
    (extract x).cost ≤ 328*(ATSOracle.size x+1)^2 := by
  have b : x.states.val ≤ ATSOracle.size x := (Listed.Wire.fits x).states
  have t : ATSOracle.size x+1 ≤ (ATSOracle.size x+1)^2 := Nat.le_self_pow (by decide) _
  unfold extract
  split
  · rename_i c a _
    have := Nat.le_trans (ATSService.charge_bound x c (target x a) x.start)
      (ATSService.quadratic _)
    dsimp only [Emit.extra]
    omega
  · dsimp only [dummy]; omega

theorem cost (w : Word) : (translate w).cost ≤ 420*(w.length+1)^2 := by
  have e := ATSDecode.parse_cost w
  have l : 1 ≤ (w.length+1)^2 := Nat.one_le_pow _ _ (by omega)
  dsimp only [translate,Emit.extra]
  split
  · dsimp only [dummy]; omega
  · rename_i y r
    have := extract_bound y
    unfold ATSOracle.size at this
    rw [← (ATSDecode.parse_iff ..).mp r] at this
    omega

theorem correct {w : Word} (promise : Promised w) :
    Binary.Yes (translate w).out ↔ Pre w := by
  obtain ⟨y,e,ok,c,a,h⟩ := promise
  rw [(Listed.Wire.decode_iff ..).mp e,encoded]
  simp only [extract,h,Emit.extra]
  rw [ATSService.request_iff]
  unfold ATSService.form
  rw [ATSQuery.vector y ok c (target y a) y.start]
  have t : InputFormula.members (target y a) =
      fun i => (y.rows i).labels[a.val] = true := by
    funext i
    simp [InputFormula.members,target]
  rw [t]
  constructor
  · exact fun v => ⟨y,Listed.Wire.roundTrip y,ok,c,a,h,v⟩
  · rintro ⟨s,r,_,k,b,u,v⟩
    rw [Listed.Wire.roundTrip] at r
    cases r
    rw [h] at u
    cases u
    exact v

theorem round_trip (w : Word) :
    Binary.Yes (translate (Binary.translate w).out).out ↔ Binary.Yes w :=
  (correct (Binary.reduction w).1).trans (Binary.pre w)

end ATL.Complexity.ATSPreWord
