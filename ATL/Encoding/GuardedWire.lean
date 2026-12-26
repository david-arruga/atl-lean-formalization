import ATL.Encoding.GuardedExpand
import ATL.Encoding.ArrivalBareComparison

/-! REP-005(2). Input with numbered menus, ordered guards and indexed
labels. Emit the explicit query-free word, including all arities and
the distinguished state, by serializing materialized destination lists.
This is the input format of the physical ATS writer. -/
namespace ATL.Encoding.Guarded
open Block Listed.Forward

structure Input where
  players : Positive
  atoms : Positive
  states : Positive
  start : Fin states.val
  rows : Fin states.val → Row players.val atoms.val states.val

namespace Input
open ToExplicit
variable {k p q : Nat} (x : Input)

def explicit : Bare.Game :=
  ⟨x.players,x.atoms,x.states,x.start,fun s => (x.rows s).expand⟩

def model := (Bare.attach x.explicit).game.toModel

def prefixBits :=
  positive.bits x.players ++ (positive.bits x.atoms ++ (positive.bits x.states ++
    (index x.states.val).bits x.start))

def packRow (r : Row k p q) (ts : List (Fin q)) : Word :=
  r.labels.toList ++ ((List.finRange k).flatMap fun i => positive.bits (r.menus i)) ++ ts.flatMap (fun t => putIndex t [])

theorem packRow_eq (r : Row k p q) :
    packRow r (materialize r).out = r.expand.bits := by
  rw [packRow,materialize_out,GameRow.bits,Block.seq_bits,tableBlock_order,List.flatMap_map]
  rfl

/-- Price a serialized bit at 16(q+1) units. This allows bounded
copying, the linear-width arithmetic for a destination digit and a
length pass. Positive widths pay for the visits to entries as well. -/
def wireRow (r : Row k p q) : Bill Word :=
  let v := materialize r
  let w := packRow r v.out
  ⟨w,v.cost + 16*(q+1)*(w.length+1)⟩

def write : Bill Word :=
  let u := batch (fun i => wireRow (x.rows i))
  let h := x.prefixBits
  ⟨h ++ u.out.flatten,u.cost + 16*(x.states.val+1)*(h.length+1)⟩

theorem write_eq : x.write.out = Bare.bits x.explicit := by
  simp only [write,batch_out,wireRow,packRow_eq,prefixBits,Bare.bits,
    Block.seq_bits,explicit,rowBlock,List.append_assoc,List.flatMap_def]

theorem read_back : Bare.readGame x.write.out = some (x.explicit,[]) := by
  rw [write_eq,Bare.readGame_iff,List.append_nil]

theorem same_game :
    x.model.AlternatingBisimulation (Bare.attach x.explicit).game.toModel Eq :=
  same x.players.property (a := x.explicit.rows) (b := x.explicit.rows) (fun _ => rfl)

def units := x.players.val + x.atoms.val + x.states.val +
  sum (fun s => mass (x.rows s))

theorem dimensions :
    x.players.val ≤ x.units ∧ x.atoms.val ≤ x.units ∧ x.states.val ≤ x.units ∧
    ∀ i, mass (x.rows i) ≤ x.units := by
  unfold units
  refine ⟨by omega,by omega,by omega,fun i => ?_⟩
  exact Nat.le_trans (local_le (fun s => mass (x.rows s)) i) (Nat.le_add_left ..)

theorem width_le (q : Nat) : indexWidth q ≤ q+1 :=
  (indexWidth_le_iff ..).mpr ⟨Nat.succ_pos _,Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt Nat.lt_two_pow_self)⟩

theorem prefix_length :
    x.prefixBits.length = x.players.val+x.atoms.val+x.states.val+3+indexWidth x.states.val := by
  simp only [prefixBits,List.length_append,positive,index,putHeader_length,
    putIndex_length,List.length_nil]
  omega

theorem arities (d : Menus k) :
    ((List.finRange k).map fun i => (d i).val+1).sum = Listed.choices d + k := by
  have aux (l : List (Fin k)) :
      (l.map fun i => (d i).val+1).sum = (l.map fun i => (d i).val).sum + l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      omega
  rw [aux,List.length_finRange]
  rfl

theorem row_length (r : Row k p q) :
    (wireRow r).out.length = p + (Listed.choices r.menus + k) + entries r.menus * indexWidth q := by
  simp only [wireRow,packRow_eq,GameRow.bits_length,GameRow.size,arities,Row.expand]

end Input
end ATL.Encoding.Guarded
