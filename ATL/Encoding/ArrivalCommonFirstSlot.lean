import ATL.Encoding.ArrivalCommonLedger

/-! Every singleton in an arrival row lists exactly the same hits.
Hence delaying the first singleton adds the full search and restoration
cost of the preceding menus, without changing the selected field. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
variable (x : GameInput) (s : Forward.State x)

def visitCharge (a : Player x) :=
  let d := degree x s
  3*(1 + 2*x.game.moveCount s a + d*(1+indexWidth x.game.copies.length)) + 2*d + 2

def singleCharge :=
  let d := degree x s
  3*(3 + d*(1+indexWidth x.game.copies.length)) + 2*d + 2

theorem charge (a : Player x) :
    let m := (Forward.row x s).moves a
    menuCost (indexWidth x.game.copies.length) m + 1 + (menu m).length =
      visitCharge x s a := by
  intro m
  have len : (menu m).length =
      1+2*m.length+mass m*(1+indexWidth x.game.copies.length) :=
    Wire.menu_length ⟨m,(Forward.row x s).positive a⟩
  have hits : mass m = degree x s := by
    unfold m
    rw [menu_mass,FiniteCGS.length_jointProfiles]
    exact GameBounds.product_eq _
  rw [menu_exact,len,hits,visitCharge]
  have e : m.length = x.game.moveCount s a := arity_eq x s a
  rw [e]; omega

theorem charge_prefix (as bs : List (Player x))
    (h : ∀ a ∈ as, x.game.moveCount s a ≠ 1) :
    seekCost (Forward.row x s) (as ++ bs) =
      (as.map (visitCharge x s)).sum + seekCost (Forward.row x s) bs := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.cons_append,seekCost,charge x s a,arity_eq,if_neg (h a (by simp)),
      ih (fun i hi => h i (by simp [hi])),List.map_cons,List.sum_cons,Nat.add_assoc]

theorem first_slot (as bs : List (Player x)) (a : Player x)
    (h : ∀ i ∈ as, x.game.moveCount s i ≠ 1) (one : x.game.moveCount s a = 1) :
    seekCost (Forward.row x s) (as ++ a::bs) =
      (as.map (visitCharge x s)).sum + singleCharge x s ∧
    commonBits (Forward.row x s) (as ++ a::bs) = proposal (Common.hits x s) := by
  constructor
  · rw [charge_prefix x s as _ h,seekCost,charge x s a,arity_eq,if_pos one,
      visitCharge,one,singleCharge]
  · have pick : (as ++ a::bs).find? (fun i => ((Forward.row x s).moves i).length == 1) = some a := by
      induction as with
      | nil => simp [arity_eq,one]
      | cons i as ih =>
        rw [List.cons_append,List.find?_cons,arity_eq,
          show (x.game.moveCount s i == 1) = false by simp [h i (by simp)]]
        exact ih (fun j hj => h j (by simp [hj]))
    rw [commonBits,pick]
    dsimp only
    have eq := List.length_eq_one_iff.mp ((arity_eq x s a).trans one)
    obtain ⟨v,hv⟩ := eq
    have m : v ∈ (Forward.row x s).moves a := by rw [hv]; simp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    have top := List.head_mem (List.ne_nil_of_length_pos ((Forward.row x s).positive a))
    have unique (p) (hp : p ∈ (Forward.row x s).moves a) : p = Forward.proposal x s a i := by
      rw [hv] at hp; exact List.mem_singleton.mp hp
    have same := unique _ top
    rw [same,singleton x s a one i]

theorem unsuccessful (as : List (Player x)) (h : ∀ i ∈ as, x.game.moveCount s i ≠ 1) :
    seekCost (Forward.row x s) as = (as.map (visitCharge x s)).sum + 1 := by
  simpa only [List.append_nil,seekCost] using charge_prefix x s as [] h

end ATL.Encoding.Listed.Forward.Common.Scanner
