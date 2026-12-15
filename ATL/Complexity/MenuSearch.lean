import ATL.Complexity.MenuPadding
import ATL.Complexity.MenuLayout

/-! Enter from the stop and move left. In state 2 the previous
cell was zero. Only the inserted pair triggers the turn. -/
namespace ATL.Complexity.MenuSearch
open Encoding Block TickPath TapeView TapeSweep WidthControl WidthPass WidthReturn CountControl
open MenuCarry

def search : Machine 6 3 where
  start := 0
  answer p := if p == 5 then some true else none
  transition p x :=
    match p.val with
    | 0 => ⟨1,x,.left⟩
    | 1 => ⟨if x == zero then 2 else 1,x,.left⟩
    | 2 => if x == zero then ⟨3,x,.right⟩ else ⟨1,x,.left⟩
    | 3 => ⟨4,guardCell,.right⟩
    | _ => if x == stopCell then ⟨5,x,.stay⟩ else ⟨4,x,.right⟩

theorem ones (n : Nat) (l r : Strip) (ne : l ≠ []) :
    Path search (prev 1 (units n ++ l) r) n (prev 1 l (units n ++ r)) := by
  have a := TapeSweep.reverse (plain n) (fun _ => one) (fun _ => one)
    (l := l) r ne (M := search) (p := 1) rfl (by intro; rfl)
  simpa [plain,units,raw,one] using a

theorem menu (d : Positive) (l r : Strip) (ne : l ≠ []) :
    let a := positive.bits d
    Path search (prev 1 ((raw 3 a).reverse ++ l) r) a.length
      (prev 1 l (raw 3 a ++ r)) := by
  obtain ⟨_|n,h⟩ := d
  · contradiction
  have e : positive.bits ⟨n+1,h⟩ = plain (n+1) ++ [false] := WidthEntry.header _
  have x := back (l := one :: (units n ++ l)) r (by simp) (M := search)
    (p := 1) (q := 2) (x := zero) (y := zero) rfl rfl
  have y := back (l := units n ++ l) (zero :: r) (by simp [ne]) (M := search)
    (p := 2) (q := 1) (x := one) (y := one) rfl rfl
  have p := join (join x y) (ones n l (one :: zero :: r) ne)
  have f : raw 3 (positive.bits ⟨n+1,h⟩) = units (n+1) ++ [zero] := by
    simp [e,units,raw,zero]
  dsimp only
  rw [f,List.reverse_append,units_rev,List.reverse_singleton,List.singleton_append,
    List.cons_append,units_succ,List.cons_append,e,List.length_append,
    show (plain (n+1)).length = n+1 by simp [plain],List.length_singleton]
  rw [show one :: units n = units n ++ [one] by
    rw [← units_succ,← units_rev (n+1),units_succ,List.reverse_cons,units_rev]]
  simp only [List.append_assoc,List.singleton_append]
  rw [show n+1+1 = 1+1+n by omega]
  exact p

theorem directory {k : Nat} (d : Menus k) (l r : Strip) (ne : l ≠ []) :
    let a := (positive.seq k).bits d
    Path search (prev 1 ((raw 3 a).reverse ++ l) r) a.length
      (prev 1 l (raw 3 a ++ r)) := by
  induction k generalizing l with
  | zero => exact .refl _
  | succ k ih =>
    let u := positive.bits (d 0)
    let w := (positive.seq k).bits (tailMenus d)
    have h := ih (tailMenus d) ((raw 3 u).reverse ++ l) (by simp [ne])
    have p := join h (menu (d 0) l (raw 3 w ++ r) ne)
    change Path search (prev 1 ((raw 3 (u ++ w)).reverse ++ l) r) (u ++ w).length
      (prev 1 l (raw 3 (u ++ w) ++ r))
    rw [List.length_append,Nat.add_comm]
    simpa only [raw,List.map_append,List.reverse_append,List.append_assoc,u,w] using p

theorem turn (l r : Strip) :
    Path search (prev 1 (zero :: zero :: l) r) 3 (view 4 (guardCell :: zero :: l) r) := by
  have a : Path search (view 1 (zero :: l) (zero :: r)) 1
      (view 2 l (zero :: zero :: r)) := left _ _ rfl rfl
  have b : Path search (view 2 l (zero :: zero :: r)) 1
      (view 3 (zero :: l) (zero :: r)) := right _ _ rfl rfl
  exact join (u := 1) (join a b) (right _ _ rfl rfl)

theorem path {k : Nat} (d : Menus k) (l r : Strip) :
    let a := (positive.seq k).bits d
    Path search (view 0 ((raw 3 a).reverse ++ zero :: zero :: l) (stopCell :: r))
      (2*a.length+5) (view 5 ((raw 3 a).reverse ++ guardCell :: zero :: l) (stopCell :: r)) := by
  let a := (positive.seq k).bits d
  have p := back (l := (raw 3 a).reverse ++ zero :: zero :: l) r (by simp)
    (M := search) (p := 0) (q := 1) (x := stopCell) (y := stopCell) rfl rfl
  have q := directory d (zero :: zero :: l) (stopCell :: r) (by simp)
  have f := forward a Symbol.input Symbol.input (guardCell :: zero :: l) (stopCell :: r)
    (M := search) (p := 4) rfl (by intro b; cases b <;> rfl)
  rw [List.map_reverse] at f
  dsimp only
  rw [show 2*a.length+5 = 1+a.length+3+a.length+1 by omega]
  exact join (join (join (join p q) (turn ..)) f) (stay _ _ rfl rfl)

end ATL.Complexity.MenuSearch
