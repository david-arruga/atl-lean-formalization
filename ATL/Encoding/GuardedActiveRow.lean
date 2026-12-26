import ATL.Encoding.GuardedTreeCopy
import ATL.Encoding.GuardedMentions

/-! REP-005(1). Read a packed destination list with indexed menus.
Pair generated guards and destinations in exactly the same enumeration
order. Labels and menu arrays are retained by reference. -/
namespace ATL.Encoding.Guarded.Active
variable {k p q : Nat}

def convert (d : Packed.Data k p q) (fallback : Fin q) : Bill (Option (Row k p q)) :=
  let t := emit d.menus d.dest
  ⟨t.out.map (fun xs => ⟨d.labels,d.menus,⟨xs,fallback⟩⟩),t.cost+7⟩

theorem reject (d : Packed.Data k p q) (i : Fin q) :
    (convert d i).out = none ↔ entries d.menus ≠ d.dest.length := by
  simp only [convert,emit_out]
  split <;> simp_all

theorem cost (d : Packed.Data k p q) (i : Fin q) :
    (convert d i).cost ≤ 9*k+(6*count d.menus+33)*entries d.menus+10 := by
  have := emit_cost d.menus d.dest
  simp only [convert]
  omega

variable (r : GameRow k p q)

def bindings (xs : List (Joint r.menus)) : Rules k q :=
  xs.map fun j => (key r.menus id j,r.next j)

def row (i : Fin q) : Row k p q :=
  ⟨r.labels,r.menus,⟨bindings r (fullProfiles r.menus),i⟩⟩

theorem pairs (xs : List (Joint r.menus)) :
    (xs.map (key r.menus id)).zip (xs.map r.next) = bindings r xs := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    change (_,_) :: ((xs.map (key r.menus id)).zip (xs.map r.next)) = _ :: bindings r xs
    rw [ih]

theorem read (i : Fin q) : (convert (Packed.pack r) i).out = some (row r i) := by
  simp only [Packed.pack,convert,emit_out,List.length_map,fullProfiles_length,
    if_true,keys,pairs,Option.map_some,row]

theorem select (i : Fin q) (j : Joint r.menus) (xs : List (Joint r.menus)) (h : j ∈ xs) :
    choose (values j) i (bindings r xs) = r.next j := by
  induction xs with
  | nil => contradiction
  | cons u xs ih =>
    change (if (key r.menus id u).eval (values j) then r.next u
      else choose (values j) i (bindings r xs)) = _
    have eq := precise r.menus id u j (values j) (fun _ => rfl)
    split
    · rename_i h; exact congrArg r.next (eq.mp h).symm
    · rename_i e; exact ih ((List.mem_cons.mp h).resolve_left (mt eq.mpr e))

theorem faithful (i : Fin q) : (row r i).expand = r := by
  have e : (fun j : Joint r.menus => (row r i).program.run j) = r.next :=
    funext fun j => select r i j _ (mem_fullProfiles r.menus j)
  exact congrArg (GameRow.mk r.labels r.menus) e

theorem length (i : Fin q) :
    Compression.formulaSize (row r i).program =
      (2*count r.menus+1)*entries r.menus+1 := by
  simp only [Compression.formulaSize,row,bindings,List.map_map,Function.comp_def,size,
    List.map_const',List.sum_replicate_nat,fullProfiles_length,Nat.mul_comm]

end ATL.Encoding.Guarded.Active
