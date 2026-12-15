import ATL.Complexity.AuxHeader

/-! A successful query leaves the head at the right blank. Walk to
the left blank and clear exactly the two cells of the auxiliary header. -/
namespace ATL.Complexity.AuxErase
open Encoding TickPath TapeView TapeSweep BankView AuxHeader

def machine : Machine 5 9 where
  start := 0
  answer p := if p == 4 then some true else none
  transition p x :=
    match p.val with
    | 0 => ⟨1,x,.left⟩
    | 1 => if x == .blank then ⟨2,x,.right⟩ else ⟨1,x,.left⟩
    | 2 => ⟨3,.blank,.right⟩
    | _ => ⟨4,.blank,.right⟩

theorem path (w : Word) :
    let a := aux ++ w
    Path machine (view 0 ((raw 9 a).reverse ++ [.blank]) [.blank]) (w.length+6)
      (view 4 (blanks 3) (suffix w)) := by
  let a := aux ++ w
  have x := back (l := (raw 9 a).reverse ++ [.blank]) [] (by simp) (M := machine)
    (p := 0) (q := 1) (x := .blank) (y := .blank) rfl rfl
  have y := TapeSweep.reverse a.reverse Symbol.input Symbol.input (l := [.blank])
    [.blank] (by simp) (M := machine) (p := 1) rfl (by intro b; cases b <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.map_reverse] at y
  have b := right [] (raw 9 a ++ [.blank]) (M := machine) (p := 1)
    (q := 2) (x := .blank) (y := .blank) rfl rfl
  have c := right [.blank] (.input false :: suffix w) (M := machine) (p := 2)
    (q := 3) (x := .input true) (y := .blank) rfl rfl
  have z := join (join (join x y) b) c
  rw [show w.length+6 = 1+a.length+1+1+1 by simp [a,aux]; omega]
  exact join z (right _ _ rfl rfl)

theorem erase (w : Word) :
    DecisionLink.Call machine w.length (fun i => Machine.initialTape (aux ++ w) (i+2))
      (w.length+6) true 0 (Machine.initialTape w) := by
  have a := TapeShift.translate 3 (path w)
  have f : TapeShift.shift 3 (view (4 : Fin 5) (blanks 3) (suffix w)) =
      ⟨4,0,Machine.initialTape w⟩ := by
    simpa only [leftPart,raw,List.map_nil,List.reverse_nil,units,List.replicate_zero,BankStart.empty,show ((3+0 : Nat) : Int) = 3 from rfl,List.nil_append,List.length_nil,Int.natCast_zero]
      using BankView.cursor (4 : Fin 5) 3 0 [] w
  rw [f] at a
  have eq : ((raw 9 (aux ++ w)).reverse ++ [Symbol.blank]).reverse ++ [Symbol.blank] =
      Symbol.blank :: (raw 9 (aux ++ w) ++ [Symbol.blank]) := by simp
  simp only [TapeShift.shift,view,eq] at a
  have t : (fun i : Int => tape (Symbol.blank :: (raw 9 (aux ++ w) ++ [Symbol.blank]))
      (i+3)) = fun i => Machine.initialTape (a := 9) (aux ++ w) (i+2) := by
    funext i
    rw [show i+3 = i+2+1 by omega,TapeShift.unpad]
  rw [t] at a
  simp only [List.length_append,List.length_reverse,raw,List.length_map,show aux.length = 2 from rfl, List.length_singleton] at a
  rw [show ((2+w.length+1 : Nat) : Int)-3 = (w.length : Int) by omega] at a
  exact ⟨4,a,rfl⟩

end ATL.Complexity.AuxErase
