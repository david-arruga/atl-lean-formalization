import ATL.Complexity.SATFullView

/-! Testing each temporal occurrence covers all claims in the closure,
including negative always claims contributed by single negation. -/
namespace ATL.Complexity.SATFullClaims
open Encoding SATCanvas SATLive SATBankTape
open SATLayerResult (W)
open SATLayerInterface (clean)
open DecisionLink DecisionSeq TypeElimination Voting
open SATIntervals

variable {n a : Nat}

theorem source (f : InputFormula n a) (e : Eventuality n a)
    (mem : e.claim ∈ closure f) :
    (match e with | .reach c u w => InputFormula.until c u w
                  | .escape c u => InputFormula.always c u) ∈ preorder f := by
  rw [closure_preorder,List.mem_eraseDups,List.mem_flatMap] at mem
  obtain ⟨g,hg,h⟩ := mem
  have sub (u : InputFormula n a) (m : InputFormula.neg u ∈ preorder f) : u ∈ preorder f := by
    have root (t : InputFormula n a) : t ∈ preorder t := by cases t <;> simp [preorder]
    clear hg mem
    induction f <;> simp [preorder] at m ⊢ <;> grind
  cases e <;> cases g <;> simp [Eventuality.claim,expansion] at h <;> grind

variable (x : FormulaInput) (v p d : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "s" => clean (atRow x p v d)
local notation "r" => (rows x v)[i.val]

def request (e : Eventuality x.players x.atoms) :=
  !decide (e.claim ∈ r) || Eventuality.hasWitness x.tree e (rows x v) i

def test : InputFormula x.players x.atoms → Bool
  | .until c u w => request x v i (.reach c u w)
  | .always c u => request x v i (.escape c u)
  | _ => true

def atPos (o : Nat) := (inspect x.players x.atoms (encodeFormula x) o).any (test x v i)

theorem agree (reach : SATBankLoop.Reachable x v) :
    (SATIndex.positions x).reverse.all (atPos x v i) = true ↔ SATLiveChecks.witnesses x v i := by
  have eq := congrArg (fun xs => xs.all (fun z => z.any (test x v i))) (preorder_at x)
  simp only [List.all_map,Function.comp_def,Option.any_some] at eq
  have rev : (SATIndex.positions x).reverse.all (atPos x v i) =
      (SATIndex.positions x).all (atPos x v i) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true]
  rw [rev,show (SATIndex.positions x).all (atPos x v i) = (preorder x.tree).all (test x v i)
    from eq,List.all_eq_true]
  have typed := isType_of_mem ((SATBankLoop.invariant x reach).2.subset
    (List.getElem_mem (l := rows x v) i.isLt))
  constructor
  · intro h e mem
    have a := h _ (source x.tree e (typed.subset _ mem))
    cases e <;> simp only [test,request,decide_eq_true mem,Bool.not_true,Bool.false_or] at a <;> exact a
  · intro h f _
    have yes (e : Eventuality x.players x.atoms) : request x v i e = true := by
      by_cases m : e.claim ∈ r
      · simp [request,h e m]
      · simp [request,m]
    cases f <;> first | rfl | exact yes _

end ATL.Complexity.SATFullClaims
