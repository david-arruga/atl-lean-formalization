import ATL.Encoding.ArrivalScan

/-! A search-free shared writer. The dictionary is built at the original
states. The reference array is filled in the order of the copy list. -/
namespace ATL.Encoding.Listed.Forward.Direct
variable (x : GameInput)

def menu (s : State x) (a : Player x) :=
  (List.finRange _).map (cell x s a)

def build (s : State x) : Row x.players.val x.atoms.val x.game.copies.length where
  labels := (x.rows s).labels
  moves a := (menu x s a).map Prod.fst
  positive a := by simpa [menu] using x.game.moves_pos s a

theorem build_eq (s : State x) : build x s = row x s := by
  simp only [build,menu,List.map_map,Function.comp_def,cell_eq,row]

def references : Id x → State x :=
  Field.pack (x.game.copies.map x.game.toModel.project) (List.length_map _)

theorem references_eq : references x = project x := by
  funext t
  simp only [references,Field.pack,Vector.getElem_mk,List.getElem_toArray,List.getElem_map]
  rfl

def table : Shared.Table :=
  ⟨x.players,x.atoms,(output x).states,x.states,first x,references x,build x,x.formula⟩

theorem table_eq : table x = Shared.pack x := by
  have b : build x = row x := funext (build_eq x)
  rw [table,b,references_eq,first_eq]
  rfl

def write (w : Word) := (decodeGame w).map fun g => Shared.encode (table g)

theorem write_eq (w : Word) : write w = Shared.write w := by
  simp only [write,Shared.write,table_eq]

theorem recovered (w : Word) :
    ((write w).bind Shared.decode).map Shared.expand = (decodeGame w).map output := by
  rw [write_eq,Shared.recovered]

theorem length {w v : Word} (ok : write w = some v) : v.length ≤ 9*w.length^3 := by
  rw [write_eq,Shared.write,Option.map_eq_some_iff] at ok
  obtain ⟨g,hg,rfl⟩ := ok
  rw [(decodeGame_iff ..).mp hg]
  exact Shared.cubic g

/-- Only the number of profile tests. Costs of producing a profile or
selecting its coordinate are separate. -/
def testsAt (s : State x) :=
  ((List.finRange x.players.val).map fun a => ((menu x s a).map Prod.snd).sum).sum

theorem exact_tests (s : State x) :
    testsAt x s = choices (row x s).menus * entries (x.rows s).menus := by
  simp only [testsAt,menu,List.map_map,Function.comp_def,cell_eq,List.map_const',
    List.sum_replicate_nat,List.length_finRange,choices,arity]
  generalize List.finRange x.players.val = as
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]

def tests := ((List.finRange x.states.val).map (testsAt x)).sum

theorem test_bound : tests x ≤ x.players.val*x.game.transitionCount*x.game.transitionCount := by
  rw [← x.game.shared_exact]
  have aux (ss : List (State x)) : (ss.map (testsAt x)).sum ≤
      (ss.map fun s => (x.game.memberships s).length).sum*x.game.transitionCount := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul,exact_tests]
      apply Nat.add_le_add _ ih
      rw [← weight]
      apply Nat.mul_le_mul ((row x s).choices_le (fun j => ⟨_,resolves x s j⟩))
      rw [GameBounds.count_eq]
      exact GameBounds.one_le_sum _ (fun t => entries (x.rows t).menus) (List.mem_finRange s)
  exact aux _

theorem test_cube : tests x ≤ (encodeGame x).length^3 := by
  have f := GameBounds.decoded (decodeGame_encode x)
  rw [Nat.pow_succ _ 2,Nat.pow_two]
  exact Nat.le_trans (test_bound x) (Nat.mul_le_mul (Nat.mul_le_mul f.players f.transitions)
    f.transitions)

end ATL.Encoding.Listed.Forward.Direct
