import ATL.Complexity.ATSClauseEmit
import ATL.Complexity.ATSClauseSource

/-! MC-011. The pointed listed word carries its own coalition and
target via a single next constructor and one label. Validity is a
promise on inputs and a proved property of every output. -/
namespace ATL.Complexity.ATSOnWords
open Encoding

def Atomic (s : Listed.Source) :=
  ∃ c a, s.formula = .next c (.atom a)

def Promised (w : Word) :=
  ∃ s, Listed.Wire.decode w = some s ∧ s.Valid ∧ Atomic s

def Holds (w : Word) :=
  ∃ s, Listed.Wire.decode w = some s ∧ ∃ h : s.Valid,
    (s.system h).toModel.Satisfies s.formula.decode s.start

def Pre (w : Word) :=
  ∃ s, Listed.Wire.decode w = some s ∧ ∃ h : s.Valid,
    ∃ c a, s.formula = .next c (.atom a) ∧
      (s.system h).toModel.cpre (InputFormula.members c)
        (fun t => (s.rows t).labels[a.val] = true) s.start

theorem agrees {w : Word} (ok : Promised w) : Pre w ↔ Holds w := by
  constructor
  · rintro ⟨s,e,h,c,a,r,l⟩
    refine ⟨s,e,h,?_⟩
    rw [r,InputFormula.decode,Model.satisfies_next_iff_cpre]
    exact l
  · rintro ⟨s,e,h,l⟩
    obtain ⟨t,d,_,c,a,r⟩ := ok
    rw [e] at d
    cases d
    rw [r,InputFormula.decode,Model.satisfies_next_iff_cpre] at l
    exact ⟨s,e,h,c,a,r,l⟩

def Represents (w : Word) (P : Prop) := Promised w ∧ (Holds w ↔ P)

theorem Represents.iff {w : Word} {P Q : Prop} (r : Represents w P) (e : P ↔ Q) :
    Represents w Q := ⟨r.1,r.2.trans e⟩

theorem Represents.pre {w : Word} {P : Prop} (r : Represents w P) :
    Pre w ↔ P := (agrees r.1).trans r.2

end ATL.Complexity.ATSOnWords

namespace ATL.Complexity.ATSClauses.Binary
open Encoding ATSOnWords
variable {m n : Nat} (x : Instance m n)

theorem target : Represents (Emit.write x).out (Satisfiable x) := by
  rw [Emit.write_eq]
  have r := Listed.Wire.roundTrip (numbered x)
  refine ⟨⟨numbered x,r,legal x,mask m,(0 : Fin 1),rfl⟩,?_⟩
  constructor
  · rintro ⟨s,e,h,d⟩
    rw [r] at e
    cases e
    exact (numbered_next x).mp d
  · exact fun h => ⟨numbered x,r,legal x,(numbered_next x).mpr h⟩

/-- Fixed images for the empty conjunction and all malformed words. -/
def yesCase : Instance 1 1 := ⟨fun _ _ => (0,true),by decide⟩
def noCase : Instance 1 2 := ⟨fun j _ => (0,j == 0),by decide⟩

theorem yes_sat : Satisfiable yesCase := ⟨fun _ => true,fun _ => ⟨0,rfl⟩⟩

theorem no_unsat : ¬ Satisfiable noCase := by
  rintro ⟨v,h⟩
  obtain ⟨i,p⟩ := h 0
  obtain ⟨j,q⟩ := h 1
  change v 0 = true at p
  change v 0 = false at q
  exact Bool.noConfusion (p.symm.trans q)

/-- Charge all input bits and allocate a clause array for the
writer. No call to the compiler or to the semantic predicate. -/
def translate (w : Word) : Emit.Tape :=
  let d := parse w
  Emit.extra (d.cost+5) (match d.out with
    | none => Emit.write noCase
    | some [] => Emit.write yesCase
    | some (c :: f) =>
      let v := pack (c :: f) (Nat.succ_pos _)
      Emit.extra v.cost (Emit.write v.out))

theorem reduction (w : Word) : Represents (translate w).out (Yes w) := by
  unfold translate
  dsimp only [Emit.extra]
  split
  · rename_i h
    apply (target noCase).iff
    simp [no_unsat,yes_iff,h]
  · rename_i h
    apply (target yesCase).iff
    simp [yes_sat,yes_iff,h,sat_nil]
  · rename_i c f h
    apply (target (pack (c :: f) (Nat.succ_pos _)).out).iff
    simp [pack_sat,yes_iff,h]

theorem pre (w : Word) : Pre (translate w).out ↔ Yes w := (reduction w).pre

theorem holds (w : Word) : Holds (translate w).out ↔ Yes w := (reduction w).2

end ATL.Complexity.ATSClauses.Binary
