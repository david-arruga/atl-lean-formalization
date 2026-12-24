import ATL.Encoding.ArrivalCommonRadixCompilerPhysical

namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
open Setup

/-! A per-row allowance, in charged signature and table units.
The menu sum counts unary digits, separately from their terminators. -/
structure Fits {k : Nat} (d : Menus k) (b n B : Nat) : Prop where
  positive : 0 < B
  players : k ≤ B
  digits : choices d ≤ B
  offset : b ≤ B
  width : indexWidth n ≤ B

variable (x : GameInput) (s : State x)
abbrev B := Measure.units x

theorem rowFits : Fits (x.rows s).menus (Direct.base x s) x.game.copies.length (B x) := by
  obtain ⟨k,_,_,n,_⟩ := Measure.scale x
  have w := (Measure.widths x).2
  rw [Compiler.volume] at n w
  let a : Player x := ⟨0,x.players.property⟩
  have h := Setup.origin x s a ⟨0,x.game.moves_pos s a⟩
  exact ⟨Nat.le_trans (Nat.succ_pos _) k, Nat.le_trans (Nat.le_succ _) k,
    Measure.localChoices x s,Nat.le_trans (by omega) n,w⟩

theorem header (rs : List Nat) :
    (Source.headers rs).length = rs.sum + rs.length ∧
    Select.cost rs = rs.sum + 2*rs.length := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    rw [Source.headers,List.flatMap_cons,List.length_append,putHeader_length,
      List.length_nil,Select.cost,List.sum_cons,List.length_cons]
    unfold Source.headers at ih
    omega

theorem data (rs : List Nat) (u : Word) :
    (Product.data rs u).length = Select.cost rs + 1 + u.length := by
  induction rs with
  | nil => simp [Product.data,Nat.add_comm,Select.cost]
  | cons r rs ih =>
    rw [Product.data,List.length_cons,putHeader_length,ih,Select.cost]
    omega

theorem chunk (rs : List Nat) (v : Nat) (u : Word) :
    (Product.input rs v u).length = Select.cost rs + v + 2 + u.length := by
  rw [Product.input,data,putHeader_length]
  omega

variable {k b n M : Nat} {d : Menus k}

theorem split (f : Fits d b n M) (a : Fin k) :
    let l := (radices d).take a.val
    let r := (radices d).drop (a.val+1)
    l.sum + (d a).val + r.sum ≤ M ∧ l.length + r.length ≤ M := by
  have e := congrArg List.sum (Source.cut d a)
  rw [List.sum_append,List.sum_cons] at e
  have g : (radices d).sum = choices d := by rw [Seek.ordered]; rfl
  have := f.digits
  have := f.players
  dsimp only
  rw [List.length_take,List.length_drop,Setup.arity]
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
