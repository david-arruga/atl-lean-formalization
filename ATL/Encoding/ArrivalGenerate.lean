import ATL.Encoding.ArrivalTapeEndpoint

/-! Generate complete unary words in canonical order, from the last
player backwards. Charge every intermediate layer, allowing full copies. -/
namespace ATL.Encoding.Listed.Forward.Generate
open Wire.Pull.Path
variable {k : Nat}

structure Layer where
  words : List Word
  written : Nat
  records : Nat
  deriving Repr, DecidableEq

def produce : {n : Nat} → Menus n → Layer
  | 0,_ => ⟨[[]],0,1⟩
  | _+1,d =>
    let t := produce (tailMenus d)
    let ws := (List.finRange (d 0).val).flatMap fun i => t.words.map (putHeader i.val)
    ⟨ws,t.written + ActionBits.size ws,t.records + ws.length⟩

theorem words (d : Menus k) : (produce d).words = ActionBits.store d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [produce,ih,ActionBits.store,build,expand_eq,List.map_flatMap,List.map_map,
      Function.comp_def,ActionBits.pack]

theorem length (d : Menus k) : (produce d).words.length = entries d := by
  rw [words,Tags.count]

theorem records (d : Menus k) : (produce d).records = (build d).cells := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [produce,ih,words,ActionBits.store,build,expand_eq,List.length_flatMap,
      List.map_map,Function.comp_def,List.length_map]

theorem small_tail (d : Menus (k+1)) :
    ActionBits.size (produce (tailMenus d)).words ≤ ActionBits.size (produce d).words := by
  have step (ws : List Word) (i : Nat) :
      ActionBits.size ws ≤ ActionBits.size (ws.map (putHeader i)) := by
    induction ws with
    | nil => exact Nat.le_refl _
    | cons w ws ih =>
      rw [List.map_cons]
      apply Nat.add_le_add _ ih
      rw [putHeader_length]
      omega
  have pos := (d 0).property
  rw [produce]
  generalize (d 0).val = n at *
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ,List.flatMap_cons]
    apply Nat.le_trans (step _ _)
    simp only [ActionBits.size,List.map_append,List.sum_append]
    exact Nat.le_add_right ..

theorem written (d : Menus k) :
    (produce d).written ≤ k * ActionBits.size (produce d).words := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (small_tail d))) (Nat.le_refl _)

end ATL.Encoding.Listed.Forward.Generate
