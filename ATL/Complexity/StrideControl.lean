import ATL.Complexity.StrideTape

/-! Count one table bit per round. The clock marks are true, the
temporary return pin is false. No data bit is overwritten. -/
namespace ATL.Complexity.StrideControl
open FieldDirectory DecisionLink FieldCell TickPath StrideTape

def save (x : Big) (b : Option Bool) : Big :=
  pack {(read x).1 with saved := b} (read x).2
def label (x : Big) (t : Tag) : Big :=
  pack {(read x).1 with tag := t} (read x).2

def home (wrap : Bool) : Fin 10 := if wrap then 5 else 4
def arrived (wrap : Bool) : Fin 10 := if wrap then 7 else 6

def machine : Machine 10 864 where
  start := 0
  answer p := if p.val < 8 then none else some (p == 8)
  transition p x :=
    let a := (read x).1
    match p.val with
    | 0 => ⟨1,save x (some false),.right⟩
    | 1 => ⟨if a.tag == .last then 2 else 1,x,.right⟩
    | 2 => if a.saved.isSome then ⟨2,x,.right⟩ else
        if a.out.isSome then ⟨3,x,.left⟩ else ⟨4,save x (some true),.left⟩
    | 3 => if a.tag == .last then ⟨5,x,.left⟩ else ⟨3,save x none,.left⟩
    | 4 | 5 => if a.saved == some false then ⟨arrived (p == 5),save x none,.right⟩
        else ⟨p,x,.left⟩
    | _ => if a.tag == .last then ⟨9,x,.stay⟩
        else ⟨8,if p == 7 then label x .more else x,.stay⟩

variable (d : FieldDirectory.Row) (s : Tape 21) (p : Int) (u : Nat)

theorem pin :
    Path machine ⟨0,p,state d s p u false⟩ 1 ⟨1,p+1,state d s p u true⟩ := by
  apply FieldLift.write (m := .right) rfl
  · simp +decide [machine,state,tape,unpack,aux,save]
  · intro j ne
    simp [state,tape,aux,ne]

theorem seek (lt : p < finish d) :
    Path machine ⟨0,p,state d s p u false⟩ ((finish d : Int)-p).toNat
      ⟨1,finish d,state d s p u true⟩ := by
  let v := state d s p u true
  have g : Path machine ⟨1,p+1,v⟩ ((finish d : Int)-(p+1)).toNat ⟨1,finish d,v⟩ := by
    apply FieldMotion.ascend _ _ (by omega) rfl
    intro j _ hi
    have e : partialTag d p j ≠ .last := fun h => by have := (terminal ..).mp h; omega
    simp +decide [machine,v,state,tape,unpack,aux,e]
  rw [show ((finish d : Int)-p).toNat = 1+((finish d : Int)-(p+1)).toNat by omega]
  exact join (pin d s p u) g

def tip : Int := (finish d : Int)+u+1

theorem reach (lt : p < finish d) :
    Path machine ⟨0,p,state d s p u false⟩ (((finish d : Int)-p).toNat+1+u)
      ⟨2,tip d u,state d s p u true⟩ := by
  let v := state d s p u true
  have cmd : machine.transition 1 (v (finish d)) = ⟨2,v (finish d),.right⟩ := by
    simp +decide [machine,v,state,tape,unpack,aux,(terminal d p _).mpr rfl]
  have z := InputCursor.unchanged rfl (show v (finish d) = _ from rfl) cmd
  have g : Path machine ⟨2,(finish d : Int)+1,v⟩ u ⟨2,tip d u,v⟩ := by
    rw [show tip d u = (finish d : Int)+1+u by unfold tip; omega]
    apply FieldMotion.right _ _ rfl
    intro j lo hi
    simp +decide [machine,v,state,tape,unpack,aux,show j ≠ p by omega,
      show finish d < j by omega,show j ≤ (finish d : Int)+u by omega]
  exact join (join (seek d s p u lt) z) g

end ATL.Complexity.StrideControl
