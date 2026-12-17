import ATL.Complexity.SATChildSearch

/-! Query either row at the same marked descriptor. Re-encode the
other track on every write because the overlay depends on the parent. -/
namespace ATL.Complexity.SATChildQueries
open Encoding SATCanvas SATChildView SATBankTape SATTableCounter SATChildSearch
open SATVirtual DecisionLink

def reverseView : TrackProduct.View space space where
  put a b := view.put b a
  get z := (view.get z).swap
  law a b := by rw [view.law]; rfl

variable {m : Nat} {M : Machine m space} {i j : Int} {t : Nat} {b : Bool}
    {s r : Tape space}

theorem parent (a : Tape space) (h : Call M i s t b j r) :
    Call (TrackProduct.lift reverseView M) i (pairTape s a) t b j (pairTape r a) :=
  TrackProduct.call reverseView a h

def query (k : Kind) (f : Bool → Bool → Bool) :=
  BooleanLink.machine f (TrackProduct.lift reverseView (SATMembership.machine k).2)
    (TrackProduct.lift view (SATMembership.machine k).2)

variable (x : FormulaInput) (v d p u w : Word)

theorem compare (pos : 0 < x.players) (hp : p.length = dim x) (hw : w.length = dim x)
    (e : Entry) (valid : SATQueryCell.Valid x e) (f : Bool → Bool → Bool) :
    let a := pairTape (atRow x p v d) (atRow x w v u)
    ∃ k ≤ 2*(501*((encodeFormula x).length+5)^6), Call (query e.kind f) e.addr a k
      (f (decide (key x e ∈ encode x p)) (decide (key x e ∈ encode x w))) e.addr a := by
  obtain ⟨_,le,h⟩ := SATMembership.complete (SATSnapshot.bank v d) p hp pos valid
  obtain ⟨_,lt,g⟩ := SATMembership.complete (SATSnapshot.bank v u) w hw pos valid
  exact ⟨_,by omega,BooleanLink.call f (parent _ h) (TrackProduct.call view _ g)⟩

def rootQuery (f : Bool → Bool → Bool) :=
  BooleanLink.machine (fun a b => f (!a) (!b))
    (TrackProduct.lift reverseView SATRootProbe.machine)
    (TrackProduct.lift view SATRootProbe.machine)

theorem roots (hp : p.length = dim x) (hw : w.length = dim x) (f : Bool → Bool → Bool) :
    let a := pairTape (atRow x p v d) (atRow x w v u)
    ∃ k ≤ 2*(2*(encodeFormula x).length+7), Call (rootQuery f) (-3) a k
      (f (p.headD false) (w.headD false)) (-3) a := by
  obtain ⟨_,le,h⟩ := SATRootProbe.call x p (SATSnapshot.bank v d) hp
  obtain ⟨_,lt,g⟩ := SATRootProbe.call x w (SATSnapshot.bank v u) hw
  have r := BooleanLink.call (fun a b => f (!a) (!b)) (parent _ h) (TrackProduct.call view _ g)
  simp only [Bool.not_not] at r
  exact ⟨_,by omega,r⟩

end ATL.Complexity.SATChildQueries
