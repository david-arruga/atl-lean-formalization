import ATL.Encoding.RelationGroupDrive

namespace ATL.Encoding.Listed.Relation.VM.Rows
open Forward Physical Group MenuControl

variable {k p q : Nat}

theorem generate (d : Menus k) :
    (Driver.localTape Layer.prog).First
      (Local.install (Layer.st .next (input d).reverse [] [false] [] 0 0 0))
      (2*(Layer.duration d+1)) (Local.install (Layer.done (ActionBits.store d))) := by
  have g := Layer.product d [] (by simp)
  rw [List.append_nil,Generate.words] at g
  exact Driver.localFirst _ (Local.physical _ (Local.halt _ g rfl rfl rfl))

def start (m l d o : Word) : State := .row (place m) (place l) (place d) (place o)
def endAt (m d o : Word) : State := .done (place m) (place d) (place o)

variable (m l d o : Word) (r : GameRow k p q)

def written := Gather.encoded (groups m (lines r))

def time :=
  2*Cut.time r.menus+1 + (2*(Layer.duration r.menus+1)+1 +
    (2*Copies.time (actions (lines r))+1 + (2*Gather.time m (lines r)+1))) + 1

theorem row (hk : 0 < k) (hm : m.length = k) {n : Nat} {s : State}
    (tail : machine.First (start m l d (Gather.push (written m r) o)) n s) :
    machine.First (start m (input r.menus ++ l) (destinations (lines r) ++ d) o)
      (time m r + n) s := by
  let v := destinations (lines r) ++ d
  let a := place m
  let b := place l
  let c := place v
  let e := place o
  have ok : Gather.fits m (lines r) := fun z h => (width r z h).trans hm.symm
  have u := Driver.localFirst Gather.prog (Gather.physical m (lines r) d o ok)
  have f := u.thenRun machine (State.gather b) (gatherLink b) (fun _ => rfl) tail
  have g := (Copies.first (actions (lines r))).thenRun machine
    (State.copy a b c e) (copyLink a b c e) (fun _ => rfl) f
  have h := generate r.menus
  have w : machine.First
      (.copy a b c e (Local.install (Copies.st .reverse (Layer.stream (ActionBits.store r.menus)) [] [])))
      (2*Copies.time (actions (lines r))+1+(2*Gather.time m (lines r)+1+n)) s := by
    rw [← generated r]
    exact g
  have j := h.thenRun machine (State.gen a b c e) (genLink a b c e) (fun _ => rfl) w
  have t := Driver.localFirst _ (Local.physical Cut.prog (Cut.first m l r.menus hm))
  have z := t.thenRun machine (State.cut c e) (cutLink c e) (fun _ => rfl) j
  have ne : (input r.menus ++ l).head?.isSome = true := by
    have le := RowMachine.players r.menus
    cases t : input r.menus with
    | nil => rw [t] at le; simp at le; omega
    | cons => rfl
  rw [time,Nat.add_right_comm _ 1 n]
  apply next rfl
  rw [start,tick,top,ne,if_pos rfl]
  simp only [Nat.add_assoc]
  simp only [Nat.add_assoc] at z
  exact z

end ATL.Encoding.Listed.Relation.VM.Rows
