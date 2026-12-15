import ATL.Complexity.CountControl

/-! The end of a binary field cannot be found by seeking a zero.
Walk to the left blank and select the count in forward order. -/
namespace ATL.Complexity.CountRewind
open Encoding TickPath TapeView TapeSweep WidthControl WidthPass WidthReturn CountControl

variable (m : Bool)

theorem raw_back (u : Word) (l r : Strip) (ne : l ≠ []) :
    Path (machine m) (prev 2 ((raw 3 u).reverse ++ l) r) u.length
      (prev 2 l (raw 3 u ++ r)) := by
  have p := TapeSweep.reverse u.reverse Symbol.input Symbol.input (l := l) r ne
    (M := machine m) (p := 2) rfl (by intro b; cases b <;> rfl)
  simpa [raw] using p

theorem used_back (j : Nat) (l r : Strip) (ne : l ≠ []) :
    Path (machine m) (prev 2 ((used j).reverse ++ l) r) j
      (prev 2 l (used j ++ r)) := by
  have p := TapeSweep.reverse (plain j) (fun _ => spent) (fun _ => spent)
    (l := l) r ne (M := machine m) (p := 2) rfl (by intro; rfl)
  simpa [plain,used] using p

def home (m : Bool) (k d j : Nat) (g : Word) (r : Strip) :=
  view (2 : State) [] (.blank :: (raw 3 (lead m k) ++
    (units d ++ (rest j g ++ r))))

theorem rewind (k d j : Nat) (g : Word) (b : Bool) (w : Word) :
    Path (machine m) (tagged m k d j g b w) (g.length+1+j+d+(lead m k).length)
      (home m k d j g (tag b :: suffixCells w)) := by
  let r := tag b :: suffixCells w
  let l := (units d).reverse ++ CountControl.guard m k
  have a := raw_back m (false :: g) ((used j).reverse ++ l) r (by simp [l,CountControl.guard])
  have c := used_back m j l (raw 3 (false :: g) ++ r) (by simp [l,CountControl.guard])
  have e := raw_back m (plain d) (CountControl.guard m k) (used j ++ (raw 3 (false :: g) ++ r))
    (by simp [CountControl.guard])
  have f := raw_back m (lead m k) [.blank] (units d ++ (used j ++ (raw 3 (false :: g) ++ r)))
    (by simp)
  have p := join (join (join a c) e) f
  simpa only [tagged,leftSide,home,rest,List.reverse_append,List.append_assoc,l,r,units,
    raw,List.map_cons,List.length_cons,plain,List.length_replicate,zero,CountControl.guard,prev] using p

theorem select (k d j : Nat) (g : Word) (r : Strip) :
    Path (machine m) (home m k d j g r) ((lead m k).length+1)
      (view 4 (CountControl.guard m k) (units d ++ (rest j g ++ r))) := by
  cases m with
  | true => exact right _ _ rfl rfl
  | false =>
    let u := units d ++ (rest j g ++ r)
    have a := right [] (units k ++ zero :: u) (M := machine false)
      (p := 2) (q := 3) (x := .blank) (y := .blank) rfl rfl
    have mid : Path (machine false) (view 3 [.blank] (units k ++ zero :: u)) k
        (view 3 ((units k).reverse ++ [.blank]) (zero :: u)) := by
      have t := forward (plain k) (fun _ => one) (fun _ => one) [.blank] (zero :: u)
        (M := machine false) (p := 3) rfl (by intro; rfl)
      simpa [plain,units,raw,one] using t
    have p := join (join a mid) (right _ _ (M := machine false)
      (p := 3) (q := 4) (x := zero) (y := zero) rfl rfl)
    simpa [home,lead,CountControl.guard,raw,units,plain,zero,u,List.append_assoc,Nat.add_comm] using p

end ATL.Complexity.CountRewind
