import ATL.Encoding.ListedProfileSpine

namespace ATL.Encoding.Listed.Wire.Pull.Path
open Schedule

/-- Prepend an entire block directly to the accumulator. The tails
remain shared. No intermediate block is copied by append. -/
def prepend (a : Nat) : List Spine → List Spine × Nat → List Spine × Nat
  | [], t => t
  | u :: us, t =>
    let r := prepend a us t
    ((a :: u) :: r.1,r.2+1)

theorem prepend_eq (a : Nat) (us : List Spine) (t : List Spine × Nat) :
    prepend a us t = (us.map (List.cons a) ++ t.1,t.2+us.length) := by
  induction us with
  | nil => simp [prepend]
  | cons u us ih => simp [prepend,ih,Nat.add_assoc]

def expand {n : Nat} (us : List Spine) : List (Fin n) → List Spine × Nat
  | [] => ([],0)
  | a :: xs => prepend a.val us (expand us xs)

theorem expand_eq {n : Nat} (us : List Spine) (xs : List (Fin n)) :
    let js := xs.flatMap fun a => us.map (List.cons a.val)
    expand us xs = (js,js.length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [expand,prepend_eq,ih,List.flatMap_cons,List.length_append,List.length_map]
    rw [Nat.add_comm]

structure Built where
  items : List Spine
  cells : Nat
  actions : Nat
  levels : Nat
  deriving Repr, DecidableEq

def build : {k : Nat} → Menus k → Built
  | 0, _ => ⟨[[]],1,0,0⟩
  | _+1, d =>
    let t := build (tailMenus d)
    let r := expand t.items (List.finRange (d 0).val)
    ⟨r.1,t.cells+r.2,t.actions+r.2,t.levels+1⟩

theorem build_eq {k : Nat} (d : Menus k) :
    (build d).items = (generate d).1.1.map encodeJoint ∧
    (build d).cells = (generate d).1.2 ∧
    (build d).levels = k ∧ (build d).actions+1 = (build d).cells := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨items,cells,levels,actions⟩ := ih (tailMenus d)
    simp only [build,generate,expand_eq,items,cells,levels,List.map_flatMap,
      List.map_map,Function.comp_def,head_step,List.length_flatMap,List.length_map]
    rw [cells] at actions
    simp only [true_and]
    omega

theorem order {k : Nat} (d : Menus k) :
    (build d).items = (fullProfiles d).map encodeJoint := by
  rw [(build_eq d).1,generate_eq,ProfileCost.erase]
  rfl

theorem count {k : Nat} (d : Menus k) : (build d).items.length = entries d := by
  rw [order,List.length_map,fullProfiles_length]

theorem unique_items {k : Nat} (d : Menus k) : (build d).items.Nodup := by
  rw [order]
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun h e => h (distinct _ _ e)) (fullProfiles_nodup d)

theorem mem {k : Nat} {d : Menus k} (j : Joint d) : encodeJoint j ∈ (build d).items := by
  rw [order]
  exact List.mem_map.mpr ⟨j,mem_fullProfiles d j,rfl⟩

end ATL.Encoding.Listed.Wire.Pull.Path
