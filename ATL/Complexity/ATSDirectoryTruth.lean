import ATL.Complexity.ATSDirectory
import ATL.Complexity.ATSClauseTarget

/-! The numbered directory interprets every classical ATL formula.
A successful target query is transported back at every named state,
with no injectivity assumption on the action enumeration. -/
namespace ATL.Complexity.ATSDirectory
open Encoding
variable {A S : Type} {p k q : Nat} {G : IndexedATS A S (Fin p)}
    (D : ATSDirectory G k q) (hk : 0 < k) (hp : 0 < p) (b : S) (u : InputFormula k p)

def source : Listed.Source where
  players := ⟨k,hk⟩
  atoms := ⟨p,hp⟩
  states := ⟨q,Nat.lt_of_le_of_lt (Nat.zero_le _) (D.points.encode b).isLt⟩
  start := D.points.encode b
  rows := D.row
  formula := u

theorem legal : (D.source hk hp b u).Valid := D.valid

def model : Model (Fin k) (Fin q) (Fin p) :=
  ((D.source hk hp b u).system (D.legal hk hp b u)).toModel

theorem transfer (C : A → Prop) : ATSChange.Step G.toModel.toGame
    (D.model hk hp b u).toGame C (fun i => C (D.agents.decode i)) D.points.decode := by
  classical
  intro U s
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨j,e⟩ := (D.model hk hp b u).exists_completion _ s m
    refine ⟨fun a _ => D.expand s j a,?_⟩
    intro w f
    let l : (D.row s).Profile := fun i =>
      if C (D.agents.decode i) then j i else Classical.choose (D.onto s i (w (D.agents.decode i)))
    have eq : D.expand s l = w := by
      funext a
      have g (i : Fin k) : D.expand s l (D.agents.decode i) = w (D.agents.decode i) := by
        rw [expand_decode]
        by_cases z : C (D.agents.decode i)
        · have e : l i = j i := if_pos z
          exact (congrArg (D.move s i) e).trans
            ((D.expand_decode s j i).symm.trans (f _ z).symm)
        · have e : l i = Classical.choose (D.onto s i (w (D.agents.decode i))) := if_neg z
          exact (congrArg (D.move s i) e).trans (Classical.choose_spec (D.onto s i _))
      have v := g (D.agents.encode a)
      rw [Numbering.decode_encode] at v
      exact v
    have ok := h l (fun i hi => (if_pos hi).trans (e i hi))
    change U (D.points.decode ((D.row s).target s l)) at ok
    rw [target,eq,Numbering.decode_encode] at ok
    exact ok
  · rintro ⟨m,h⟩
    refine ⟨fun i hi => Classical.choose (D.onto s i (m (D.agents.decode i) hi)),?_⟩
    intro j e
    change U (D.points.decode ((D.row s).target s j))
    rw [D.target s j,Numbering.decode_encode]
    apply h
    intro a ha
    have f (i : Fin k) (hi : C (D.agents.decode i)) :
        D.expand s j (D.agents.decode i) = m (D.agents.decode i) hi := by
      rw [D.expand_decode s j i]
      exact (congrArg (D.move s i) (e i hi)).trans (Classical.choose_spec (D.onto s i _))
    have v := f (D.agents.encode a)
    rw [Numbering.decode_encode] at v
    exact v ha

theorem labels_eq (i : Fin q) (t : Fin p) :
    (D.model hk hp b u).label i t ↔ G.label (D.points.decode i) t := by
  change (D.row i).labels[t.val] = true ↔ _
  simp only [row,Vector.getElem_ofFn,Fin.eta,D.label]

theorem truth (f : Formula A (Fin p)) :
    (D.model hk hp b u).Satisfies (ATSChange.pull D.agents.decode f) =
      fun i => G.toModel.Satisfies f (D.points.decode i) :=
  ATSChange.truth _ _ _ _ (D.labels_eq hk hp b u) (D.transfer hk hp b u) f

theorem on_word (f : Formula A (Fin p))
    (e : u.decode = ATSChange.pull D.agents.decode f) :
    ATSOnWords.Holds (Listed.Wire.encode (D.source hk hp b u)) ↔ G.toModel.Satisfies f b := by
  have v : (D.model hk hp b u).Satisfies u.decode (D.points.encode b) ↔
      G.toModel.Satisfies f b := by
    simp only [e,D.truth hk hp b u,Numbering.decode_encode]
  constructor
  · rintro ⟨y,d,h,w⟩
    rw [Listed.Wire.roundTrip] at d
    cases d
    exact v.mp w
  · exact fun h => ⟨_,Listed.Wire.roundTrip _,D.legal hk hp b u,v.mpr h⟩

end ATL.Complexity.ATSDirectory
