import ATL.Encoding.RelationGroupRow

namespace ATL.Encoding.Listed.Relation.VM.Rows
open Forward Group Validation

variable {k p q : Nat} (m : Word)
def elapsed (rs : List (GameRow k p q)) := (rs.map (time m)).sum
def output (rs : List (GameRow k p q)) := rs.flatMap (written m)

theorem batch (rs : List (GameRow k p q)) (d o : Word) (hk : 0 < k) (hm : m.length = k) :
    machine.First (start m (rs.flatMap Streams.menu)
      (Numeral.unary (rs.flatMap Numeral.targets) ++ d) o)
      (elapsed m rs + 1) (endAt m d (Gather.push (output m rs) o)) := by
  induction rs generalizing o with
  | nil => exact next rfl (Driver.immediate _ _ rfl)
  | cons r rs ih =>
    have e : Numeral.unary ((r::rs).flatMap Numeral.targets) =
        destinations (lines r) ++ Numeral.unary (rs.flatMap Numeral.targets) := by
      rw [paired,List.flatMap_cons,Numeral.unary,List.flatMap_append]
      rfl
    rw [e,List.append_assoc,output,List.flatMap_cons,List.flatMap_cons,Gather.push_append,elapsed,
      List.map_cons,List.sum_cons,Nat.add_assoc]
    exact row m _ _ o r hk hm (ih _)

variable (x : Bare.Game)
def ticks := elapsed m (Streams.rows x) + 1
def bits := output m (Streams.rows x)

theorem first (h : m.length = x.players.val) :
    machine.First (start m (Streams.menus x) (Numeral.unary (Numeral.tape x)) [])
      (ticks m x) (endAt m [] (bits m x).reverse) := by
  have g := batch m (Streams.rows x) [] [] x.players.property h
  simp only [Gather.push,List.append_nil] at g
  exact g

open RelationCheck

def record {n : Nat} (xs : List (List (Fin n))) :=
  Gather.encoded (xs.map (List.map Fin.val))

def menus (X : Table q p) := (List.finRange q).flatMap fun s => record (X.menu s)

theorem proposals_eq (a : Fin x.players.val → Bool) :
    bits (Group.mask a) x = (List.finRange x.states.val).flatMap fun s =>
      record (proposals (Bare.attach x).game a s) := by
  simp only [bits,output,Streams.rows,List.flatMap_map,written,Group.result,record]
  rfl

theorem table_eq {u v : Block.Positive} (X : Board u v q) (a : Fin u.val → Bool) :
    bits (Group.mask a) (Consumer.image (source X)) = menus (table X a) := by
  erw [proposals_eq (Consumer.image (source X)) a]
  simp only [menus,table,Table.menu,prepare,Vector.getElem_ofFn]
  rfl

end ATL.Encoding.Listed.Relation.VM.Rows
