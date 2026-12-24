import ATL.Encoding.ArrivalCommonRadixTransfer

/-! From the first label of each row to the first label of the next.
Only the header supplies the initial base. Subsequent bases are outputs
of the menu product and table scan. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Driver
open Block

variable {k p q : Nat} (y : GameRow k p q) (b n r : Nat)

def commands := Source.program y.labels.toList y.menus b n

def rowTime :=
  packTime p k b (indexWidth n) (indexWidth q) r +
  (PrefixRun.steps y.menus b n p +
  (unpackTime p k b (indexWidth n) (indexWidth q) r +
  (((commands y b n).length+1) + (Advance.steps y.menus (indexWidth q)+1))))

theorem row (hk : 0 < k) (u a : Word) :
    Local.run prog (rowTime y b n r)
      (ready (y.bits ++ u) a p k b (indexWidth n) (indexWidth q) (r+1)) =
      ready u ((commands y b n).reverse ++ a) p k (b + entries y.menus)
        (indexWidth n) (indexWidth q) r := by
  let f := record a p k b (indexWidth n) (indexWidth q) r
  let v := commands y b n
  let m := Source.headers (Setup.radices y.menus) ++ Source.rest y u
  have g := simulate f ⟨0,rfl⟩ (PrefixRun.complete y.menus b n (Source.rest y u) [] hk y.labels.toList)
  simp only [Vector.length_toList,List.append_nil] at g
  have e : y.bits ++ u = y.labels.toList ++ m := by
    simp only [GameRow.bits,Source.heads,m,Source.rest,List.append_assoc]
  have z := Advance.complete (ctx (v.reverse ++ a) p (indexWidth n) r)
    y.menus b (indexWidth q) ((tableBlock q y.menus).bits y.next) u
    (tableBlock_length y.menus y.next)
  rw [rowTime,e,Local.add,pack,Local.add]
  change Local.run prog _ (Local.run prog _ (wrap f
    (PrefixRun.boot (y.labels.toList ++ m) p k b n []))) = _
  unfold m
  rw [g,Local.add,unpack,Local.add,commands,send,Local.add]
  change Local.run prog 1 (Local.run prog _ (skip (Advance.boot
    (ctx (v.reverse ++ a) p (indexWidth n) r) (Source.headers (Setup.radices y.menus) ++
      ((tableBlock q y.menus).bits y.next ++ u)) k b (indexWidth q)))) = _
  rw [Local.segment Advance.prog prog skip skipStep z]
  rfl

variable (x : GameInput)
def elapsed : List (State x) → Nat
  | [] => 0
  | s::t => rowTime (x.rows s) (Direct.base x s) x.game.copies.length t.length + elapsed t

def stream (t : List (State x)) := (t.flatMap (RadixRow.commands x)).flatMap RadixRow.code

def atRow (m a : Word) (b r : Nat) :=
  ready m a x.atoms.val x.players.val b (indexWidth x.game.copies.length)
    (indexWidth x.states.val) r

theorem batch (l t : List (State x)) (u a : Word)
    (h : List.finRange x.states.val = l ++ t) :
    Local.run prog (elapsed x t)
      (atRow x (Source.later x t u) a (Source.offset x l) t.length) =
      atRow x u ((stream x t).reverse ++ a) x.game.copies.length 0 := by
  induction t generalizing l a with
  | nil =>
    rw [List.append_nil] at h
    subst l
    rw [Source.offset,FiniteCGS.length_copies,GameBounds.count_eq]
    rfl
  | cons s t ih =>
    have step := ih (l ++ [s]) ((commands (x.rows s) (Direct.base x s)
      x.game.copies.length).reverse ++ a) (by simpa using h)
    have add : Source.offset x (l ++ [s]) = Direct.base x s + entries (x.rows s).menus := by
      rw [← Source.at_head x l s t h]
      simp [Source.offset,degree,Nat.add_assoc]
    rw [add] at step
    have e : Source.later x (s::t) u = (x.rows s).bits ++ Source.later x t u := by
      simp [Source.later,List.append_assoc]
    rw [e,elapsed,Local.add,Source.at_head x l s t h,List.length_cons,atRow,
      row _ _ _ _ x.players.property]
    simp only [atRow,commands,Source.stream,stream,List.flatMap_cons,List.flatMap_append,
      List.reverse_append,List.append_assoc] at step ⊢
    exact step

end ATL.Encoding.Listed.Forward.Common.Restricted.Driver
