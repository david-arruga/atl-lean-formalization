import ATL.Encoding.GuardedActive

/-! REP-005(1). Generate guards directly in the profile order
used by the packed table. No index reads from a nested profile
are needed. The intermediate lists share tails of conjunctions.
The final writer copies those tails separately for each test. -/
namespace ATL.Encoding.Guarded.Active
variable {k n b : Nat}

def prepend (a : Fin k) (v : Nat) (rest : List (Guard k)) :
    List (Guard k) → Bill (List (Guard k))
  | [] => ⟨rest,1⟩
  | g :: gs =>
    let t := prepend a v rest gs
    ⟨.conj (.atom a v) g :: t.out,t.cost+5⟩

theorem prepend_spec (a : Fin k) (v : Nat) (rest gs : List (Guard k)) :
    (prepend a v rest gs).out = (gs.map fun g => Guard.conj (.atom a v) g) ++ rest ∧
    (prepend a v rest gs).cost = 5*gs.length+1 := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih => simp only [prepend,ih.1,ih.2,List.map_cons,List.cons_append,
      List.length_cons,true_and]; omega

/-- Include an allowance for generating the list of legal digits
in increasing order. One indexed value is available per cell. -/
def blocks (a : Fin k) (gs : List (Guard k)) : List (Fin b) → Bill (List (Guard k))
  | [] => ⟨[],2⟩
  | v :: vs =>
    let t := blocks a gs vs
    let u := prepend a v.val t.out gs
    ⟨u.out,t.cost+u.cost+6⟩

theorem blocks_spec (a : Fin k) (gs : List (Guard k)) (vs : List (Fin b)) :
    (blocks a gs vs).out =
      vs.flatMap (fun v => gs.map (fun g => Guard.conj (.atom a v.val) g)) ∧
    (blocks a gs vs).cost = (5*gs.length+7)*vs.length+2 := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    have t := prepend_spec a v.val (blocks a gs vs).out gs
    simp only [blocks,t.1,t.2]
    simp only [ih.1,ih.2,List.flatMap_cons,List.length_cons,Nat.mul_succ,true_and]
    omega

def keys (d : Menus n) (f : Fin n → Fin k) := (fullProfiles d).map (key d f)

theorem keys_len (d : Menus n) (f : Fin n → Fin k) : (keys d f).length = entries d := by
  rw [keys,List.length_map,fullProfiles_length]

theorem layer (d : Menus (n+1)) (f : Fin (n+1) → Fin k) :
    let gs := keys (tailMenus d) (fun i => f i.succ)
    keys d f = if (d 0).val = 1 then gs
      else (blocks (f 0) gs (List.finRange (d 0).val)).out := by
  intro gs
  unfold keys
  rw [fullProfiles_succ,List.map_flatMap]
  have z (v : Fin (d 0).val) :
      ((fullProfiles (tailMenus d)).map (joinMove (d:=d) v)).map (key d f) =
        if (d 0).val = 1 then gs
        else gs.map (fun g => Guard.conj (.atom (f 0) v.val) g) := by
    rw [List.map_map]
    split
    · rename_i h
      exact List.map_congr_left fun j _ => by
        change key d f (joinMove v j) = _
        rw [key,if_pos h]
        rfl
    · rename_i h
      unfold gs keys
      rw [List.map_map]
      exact List.map_congr_left fun j _ => by
        change key d f (joinMove v j) = _
        rw [key,if_neg h]
        rfl
  change ((List.finRange (d 0).val).flatMap fun v =>
    ((fullProfiles (tailMenus d)).map (joinMove (d:=d) v)).map (key d f)) = _
  simp only [z]
  split
  · rename_i h
    have e : ∀ (m : Nat), m = 1 → (List.finRange m).flatMap (fun _ => gs) = gs := by
      intro m g
      subst m
      simp [List.finRange_succ]
    exact e _ h
  · exact (blocks_spec _ _ _).1.symm

end ATL.Encoding.Guarded.Active
