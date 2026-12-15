import ATL.Complexity.BitSlot

/-! Discharge the field premise on the guarded layout for widths
of one. The menu sizes and payload are unrestricted. -/
namespace ATL.Complexity.BitTable
open Encoding Block Skip DecisionLink TapeView TapeSweep WidthControl MenuCarry MenuSweep MenuCall
open MenuLayout BitSlot TableCycle

def states (two : Bool) : Nat := if two then 2 else 1

variable {k : Nat} {d : Menus k} {ds : Digits}

theorem bit (two b : Bool) (w : Word) :
    dropValue (index (states two)) (b :: w) = if two || !b then some w else none := by
  cases two <;> cases b <;> rfl

theorem endpos (l r : Strip) (h : Ready d ds) :
    prev (3 : P) (marks ds ++ guardCell :: l) (stopCell :: r) =
      ⟨3,pos l d,frame l ds r⟩ := by
  have e := start l r h
  have a := congrArg Config.head e
  have b := congrArg Config.tape e
  cases f : marks ds ++ guardCell :: l with
  | nil => simp at f
  | cons x xs =>
    rw [f] at a b
    simp only [prev,view] at a b ⊢
    rw [a,b]

theorem field (two : Bool) (d : Menus k) (l : Strip) (w : Word) :
    Field (reader two) (states two) d l (window w) (2*w.length+3) w := by
  rintro ds h t ⟨u,rfl⟩
  have a := seek two (marks ds ++ guardCell :: l) u t
  have eq := finish l (u.map seen ++ WidthReturn.suffixCells t) h 0
  have i := congrArg Config.head eq
  have j := congrArg Config.tape eq
  simp only [view] at i j a
  rw [i,j] at a
  rw [split_window]
  cases e : dropValue (index (states two)) t with
  | none =>
    have bad : t = [] ∨ (two = false ∧ ∃ v, t = true :: v) := by
      cases t with
      | nil => exact Or.inl rfl
      | cons b t =>
        rw [bit] at e
        cases two <;> cases b <;> simp_all
    obtain ⟨j,v,p⟩ := BitSlot.reject two u t bad (l := marks ds ++ guardCell :: l)
    exact ⟨1+u.length+1,by rw [List.length_append]; omega,j,v,4,TickPath.join a p,rfl⟩
  | some r =>
    cases t with
    | nil =>
      cases two <;> change none = some r at e <;> contradiction
    | cons b t =>
      rw [bit] at e
      split at e
      · rename_i ok
        cases e
        have p := accept two b (marks ds ++ guardCell :: l) u r (by simp) ok
        rw [endpos l _ h] at p
        have eq : window (u ++ b :: r) r = (u ++ [b]).map seen ++ WidthReturn.suffixCells r := by
          simpa only [List.append_assoc,List.singleton_append] using split_window (u ++ [b]) r
        dsimp only
        rw [eq]
        exact ⟨1+u.length+(1+u.length+1),by rw [List.length_append]; omega,
          3,TickPath.join a p,rfl⟩
      · contradiction

theorem table (two : Bool) (d : Menus k) (l : Strip) (w : Word) :
    Runs (reader two) d l (window w) (fresh d) w (RowScan.successors (states two) (entries d) w)
      ((w.length+1)*(2*w.length+2*((positive.seq k).bits d).length+7)) := by
  have h := TableCycle.table (field two d l w)
  rw [show indexWidth (states two) = 1 by cases two <;> rfl,Nat.div_one,unitCost,
    show 2*w.length+3+2*((positive.seq k).bits d).length+4 =
      2*w.length+2*((positive.seq k).bits d).length+7 by omega] at h
  exact h

end ATL.Complexity.BitTable
