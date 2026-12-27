import ATL.Complexity.ATSReplayStacks

/-! Each query bit is popped exactly once. Earlier questions are discarded,
the current one is delivered in transmission order. -/
namespace ATL.Complexity.ATSOracleTape.Engine
open Encoding ATSStack
variable {n a : Nat} (T : Table n a)

theorem clear (u : Fin n) (s : Symbol a) (l r : List (Symbol a))
    (t : Nat) (prior z bs : Word) :
    (program T).Path (pack (.erase u s) l r t prior z bs []) (bs.length+1)
      (pack (.run u s) l r t prior z [] []) := by
  induction bs with
  | nil => exact Program.Path.step rfl
  | cons b bs ih =>
    have e : (program T).tick (pack (.erase u s) l r t prior z (b::bs) []) =
        pack (.erase u s) l r t prior z bs [] := by
      simp only [program,Program.tick,answer,command,tops,pack,List.map_cons,List.head?_cons]
      congr 1
      funext k
      cases k <;> rfl
    exact ((Program.Path.step e).trans ih).mono (by simp; omega)

theorem send (l r : List (Symbol a)) (t : Nat) (z bs q : Word) :
    (program T).Path (pack .flip l r t [] z bs q) (bs.length+1)
      (pack .test l r t [] z [] (bs.reverse ++ q)) := by
  induction bs generalizing q with
  | nil => exact Program.Path.step rfl
  | cons b bs ih =>
    have e : (program T).tick (pack .flip l r t [] z (b::bs) q) =
        pack .flip l r t [] z bs (b::q) := by
      simp only [program,Program.tick,answer,command,tops,pack,List.map_cons,List.head?_cons]
      congr 1
      funext k
      cases k <;> rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ((Program.Path.step e).trans (ih (b::q))).mono (by simp; omega)

theorem consume (y : Frame n a) (t : Nat) (b : Bool) (bs z : Word)
    (h : T.answer y.control = none) {l r : Fin n}
    (c : T.instruction y.control y.cells.here = .ask l r) :
    (program T).Path (ready y (t+1) (b::bs) z) (y.back.length+2)
      (ready (y.reply l r b) t bs z) := by
  have e : (program T).tick (ready y (t+1) (b::bs) z) =
      pack (.erase (if b then r else l) y.cells.here)
        y.cells.left y.cells.right t bs z y.back [] := by
    simp only [program,Program.tick,answer,command,tops,ready,pack,List.map_cons,
      h,c,List.replicate_succ,List.head?_cons,bit]
    congr 1
    funext k
    cases k <;> rfl
  exact ((Program.Path.step e).trans (clear T _ _ _ _ _ _ _ _)).mono (by omega)

theorem deliver (y : Frame n a) (t : Nat) (z : Word)
    (h : T.answer y.control = none) {l r : Fin n}
    (c : T.instruction y.control y.cells.here = .ask l r) :
    (program T).Path (ready y (t+1) [] z) (y.back.length+2)
      (pack .test y.cells.left y.cells.right (t+1) [] z [] y.back.reverse) := by
  have e : (program T).tick (ready y (t+1) [] z) =
      pack .flip y.cells.left y.cells.right (t+1) [] z y.back [] := by
    simp only [program,Program.tick,answer,command,tops,ready,pack,h,c,
      List.replicate_succ,List.head?_cons,List.map_nil,List.head?_nil,still]
    rfl
  have k := (Program.Path.step e).trans (send T _ _ _ _ _ _)
  rw [List.append_nil] at k
  exact k.mono (by omega)

end ATL.Complexity.ATSOracleTape.Engine
