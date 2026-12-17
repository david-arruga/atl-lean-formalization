import ATL.Complexity.SATScatter
import ATL.Complexity.SATBuildTypes

/-! A fixed-slot representation of the current list. Moving from a
subset index to an index of the dense list counts earlier live bits. -/
namespace ATL.Complexity.SATLive
open Encoding SATChoices SATScatter SATTableCounter SATTypeLoop SATIntervals TypeElimination

variable (x : FormulaInput)
def candidates := (masks (dim x)).map (pick (closure x.tree))
def rows (v : Word) := pick (candidates x) v
def Fits (v : Word) := v.length = 2^(dim x)
def decisions (rs : List (List (InputFormula x.players x.atoms))) :=
  (List.finRange rs.length).map (passes x.tree rs)
def step (v : Word) := scatter v (decisions x (rows x v))

theorem all_rows : candidates x = subsets (closure x.tree) := by
  rw [candidates,dim,(SATRetain.size x).1,SATChoices.ordered]

theorem size : (candidates x).length = 2^(dim x) := by simp [candidates,count]

theorem initial : rows x (flags x) = types x.tree := by
  have eq := SATTypeRead.exact_types x
  have proj : SATMaskTypes.input (SATTypeRead.output x) = SATReadRows.output x :=
    SATMaskTypes.projection x _ _
  have len : (domain x).length = dim x := by
    rw [domain,SATRowInterface.expands,List.length_map,dim,(SATRetain.size x).1]
  unfold SATTypeRead.decode at eq
  rw [proj] at eq
  change (pick (masks (domain x).length) (SATTypeRead.vector (SATTypeRead.output x)
    (masks (domain x).length).length)).map (pick (domain x)) = _ at eq
  rw [len,count,← SATTypeRead.length,SATTypeRead.reads,domain,SATRowInterface.expands] at eq
  have map : (rows x (flags x)).map (List.map payload) =
      (types x.tree).map (List.map payload) := by
    rw [rows,candidates,← transfer,List.map_map]
    simpa [List.map_map,Function.comp_def,transfer] using eq
  have inj {α β : Type} (f : α → β) (h : ∀ a b, f a = f b → a = b)
      (u v : List α) (e : u.map f = v.map f) : u = v := by
    induction u generalizing v with
    | nil => simpa using e.symm
    | cons a u ih =>
      cases v with
      | nil => simp at e
      | cons b v =>
        simp only [List.map_cons,List.cons.injEq] at e
        rw [h a b e.1,ih v e.2]
  exact inj _ (fun u v => inj payload (fun _ _ => payload_inj.mp) u v) _ _ map

theorem live_row (v : Word) (j : Nat) (live : v[j]? = some true) :
    (rows x v)[rank v j]? = ((masks (dim x))[j]?).map (pick (closure x.tree)) := by
  rw [rows,address _ _ _ live,candidates,List.getElem?_map]

theorem fits (v : Word) (h : Fits x v) : Fits x (step x v) := by
  rw [Fits,step,SATScatter.length]; exact h

theorem round (v : Word) : rows x (step x v) = prune x.tree (rows x v) := by
  rw [step,rows,compose _ _ _ (by simp [decisions,rows])]
  change pick (rows x v) (decisions x (rows x v)) = _
  generalize rows x v = rs
  have restore : (List.finRange rs.length).map (fun i => rs[i.val]) = rs := by
    apply List.ext_getElem <;> simp
  rw [prune_eq_individual,← SATTypeRead.filter_eq,decisions,transfer,restore]

theorem dead (v : Word) (j : Nat) (h : v[j]? = some false) :
    (step x v)[j]? = some false := no_revival _ _ _ h

end ATL.Complexity.SATLive
