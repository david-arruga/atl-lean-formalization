import ATL.Complexity.SATHeaders
import ATL.Complexity.TapeShift

/-! Supply the leading field required by the three-field tree reader.
The original word stays at its original addresses. -/
namespace ATL.Complexity.SATPrefix
open Encoding DecisionLink InputCursor TickPath
variable {a : Nat}

def padded (w : Word) : Tape a := fun i =>
  Machine.initialTape (true :: false :: w) (i+2)

theorem cells (w : Word) (i : Int) :
    padded (a := a) w i =
      if i = -2 then .input true else if i = -1 then .input false
      else Machine.initialTape w i := by
  by_cases h : i = -2
  · subst i; rfl
  by_cases g : i = -1
  · subst i; rfl
  rw [if_neg h,if_neg g]
  unfold padded
  by_cases b : i < 0
  · rw [Machine.initialTape_blank _ _ (by omega),Machine.initialTape_blank _ _ (by omega)]
  simp only [Machine.initialTape,if_neg b,if_neg (show ¬ i+2 < 0 by omega),
    show (i+2).toNat = i.toNat+2 by omega]
  rfl

theorem window (a : Nat) (w : Word) : At (padded (a := a) w) 0 w := by
  intro r le
  rw [cells,if_neg (by omega),if_neg (by omega)]
  exact start a w r le

def prepare (a : Nat) : Machine 5 a where
  start := 0
  answer q := if q == 4 then some true else none
  transition q y := match q.val with
    | 0 => ⟨1,y,.left⟩
    | 1 => ⟨2,.input false,.left⟩
    | 2 => ⟨3,.input true,.right⟩
    | _ => ⟨4,y,.right⟩

theorem write (a : Nat) (w : Word) :
    Call (prepare a) 0 (Machine.initialTape w) 4 true 0 (padded w) := by
  let s := Machine.initialTape (a := a) w
  have first : Path (prepare a) ⟨0,0,s⟩ 1 ⟨1,-1,s⟩ :=
    unchanged (m := .left) rfl rfl rfl
  have mid : Path (prepare a) ⟨1,-1,s⟩ 2 ⟨3,-1,padded w⟩ := by
    have eq : (prepare a).tick ((prepare a).tick ⟨1,-1,s⟩) = ⟨3,-1,padded w⟩ := by
      change Config.mk (3 : Fin 5) (-1) (fun i =>
        if i = -2 then Symbol.input true else if i = -1 then Symbol.input false else s i) = _
      rw [show padded (a := a) w = _ from funext (cells w)]
    rw [← eq]
    exact .cons rfl (.cons rfl (.refl _))
  have last : Path (prepare a) ⟨3,-1,padded w⟩ 1 ⟨4,0,padded w⟩ :=
    unchanged (m := .right) rfl rfl rfl
  exact ⟨4,join (join first mid) last,rfl⟩

end ATL.Complexity.SATPrefix
