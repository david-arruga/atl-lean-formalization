import ATL.Encoding.ListedProjectExpandLookup

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

variable {u : Nat}

def outRows (d : Fin q → Row k p u) (is : List (Fin q)) := is.flatMap fun i => rowBits (d i)
def fees (d : Fin q → Row k p u) (is : List (Fin q)) := (is.map (fee d)).sum

theorem rows (d : Fin q → Row k p u) (is : List (Fin q)) (o : Word) :
    run (fees d is) (.next,reader d (codes is) o) =
      (.next,reader d [] (push (outRows d is) o)) := by
  induction is generalizing o with
  | nil => rfl
  | cons i is ih =>
    rw [show outRows d (i::is) = rowBits (d i) ++ outRows d is from rfl,push_append]
    exact join (single d i (codes is) o) (ih _)

def keysOf (d : Bare.Table) := (List.finRange d.states.val).map d.ref
def head (d : Bare.Table) := Model.pre d.players.val d.atoms.val d.states.val d.start
def input (d : Bare.Table) := pre d.players.val d.atoms.val d.states.val d.keys.val d.start
def result (d : Bare.Table) := frame.bits (prefixOf (Bare.expand d))

theorem input_eq (d : Bare.Table) :
    Bare.encode d = input d ++ (codes (keysOf d) ++ dir (table d.dict)) := by
  simp only [Bare.encode,input,pre,keysOf,table,codes,dir,List.flatMap_map,List.append_assoc]
  rfl

theorem result_eq (d : Bare.Table) :
    result d = head d ++ outRows d.dict (keysOf d) := by
  simp only [head,Model.pre,keysOf,outRows,List.flatMap_map,List.append_assoc]
  rfl

theorem size (d : Bare.Table) : (codes (keysOf d)).length = d.states.val * indexWidth d.keys.val := by
  simp only [codes,keysOf,List.flatMap_map]
  exact Shared.ref_length _ _ d.ref

def setupTime (d : Bare.Table) := headerTime d.players.val d.atoms.val d.states.val d.keys.val +
  cost d.states.val d.keys.val + (d.states.val*indexWidth d.keys.val+1)

theorem setup (d : Bare.Table) :
    run (setupTime d) (boot (Bare.encode d)) =
      (.next,reader d.dict (codes (keysOf d)) (push (head d) [])) := by
  let xs := keysOf d
  let w := dir (table d.dict)
  let o := push (head d) []
  let s := base w o d.players.val d.atoms.val 0 d.keys.val
    (indexWidth d.states.val) (indexWidth d.keys.val)
  have a := header d.players.val d.atoms.val _ _ d.start d.keys.property (codes xs++w)
  have b := splitRefs s xs w []
  have h : xs.length = d.states.val := by simp [xs,keysOf]
  dsimp only at b
  rw [h] at b
  have t := flip s (push (codes xs) []) []
  rw [Model.length,Model.inverse,size] at t
  rw [input_eq]
  exact join (join a b) t

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
