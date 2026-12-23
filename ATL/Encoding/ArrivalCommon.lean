import ATL.Encoding.ArrivalBareComparison

/-! Share singleton proposals inside each dictionary row. The encoder reads
only the listed table. An empty outer list is a local reference, distinct
from a menu containing one empty proposal. -/
namespace ATL.Encoding.Listed.Forward.Common
variable {k p u : Nat}

structure Entry (k p u : Nat) where
  labels : Vector Bool p
  targets : List (Fin u)
  slots : Fin k → List (List (Fin u))

def select (r : Row k p u) :=
  (List.finRange k).find? fun a => (r.moves a).length == 1

def pack (r : Row k p u) : Entry k p u where
  labels := r.labels
  targets := match select r with
    | none => []
    | some a => (r.moves a).head (List.ne_nil_of_length_pos (r.positive a))
  slots a := if (r.moves a).length = 1 then [] else r.moves a

def resolve (e : Entry k p u) (a : Fin k) :=
  if e.slots a = [] then [e.targets] else e.slots a

def unpack (e : Entry k p u) : Row k p u where
  labels := e.labels
  moves := resolve e
  positive a := by
    unfold resolve
    split
    · simp
    · rename_i h; cases he : e.slots a with
      | nil => exact False.elim (h he)
      | cons => simp

variable (x : GameInput) (s : State x) (a : Player x)

def hits := (x.game.jointProfiles s).map fun j => x.game.number (.hit s j)

theorem singleton (h : x.game.moveCount s a = 1) (i : Act x s a) :
    proposal x s a i = hits x s := by
  unfold proposal hits
  rw [List.filter_eq_self.mpr]
  · rfl
  intro j _
  apply decide_eq_true
  apply Fin.ext
  have hi := i.isLt
  have hj := (j a).isLt
  omega

theorem single_menu (h : x.game.moveCount s a = 1) :
    (row x s).moves a = [hits x s] := by
  change (List.finRange (x.game.moveCount s a)).map (proposal x s a) = _
  rw [List.map_congr_left (g := fun _ => hits x s) (fun i _ => singleton x s a h i),
    List.map_const',List.length_finRange,h]
  rfl

theorem arity_eq : ((row x s).moves a).length = x.game.moveCount s a := arity x s a

theorem shared (h : x.game.moveCount s a = 1) :
    (pack (row x s)).targets = hits x s := by
  unfold pack
  dsimp only
  split
  · rename_i e
    exact False.elim ((List.find?_eq_none.mp e a (List.mem_finRange a))
      (beq_iff_eq.mpr ((arity_eq x s a).trans h)))
  · rename_i b e
    unfold select at e
    have he := List.find?_some e
    have hb := (arity_eq x s b).symm.trans (beq_iff_eq.mp he)
    simp [single_menu x s b hb]

theorem slot : (pack (row x s)).slots a =
    if x.game.moveCount s a = 1 then [] else (row x s).moves a := by
  simp only [pack,arity_eq]

theorem recover_move :
    resolve (pack (row x s)) a = (row x s).moves a := by
  unfold resolve
  rw [slot]
  by_cases h : x.game.moveCount s a = 1
  · rw [if_pos h,if_pos rfl,shared x s a h,single_menu x s a h]
  · rw [if_neg h,if_neg (List.ne_nil_of_length_pos ((row x s).positive a))]

theorem recover_row : unpack (pack (row x s)) = row x s := by
  have ext {k p u : Nat} (r t : Row k p u) (l : r.labels = t.labels) (m : r.moves = t.moves) : r = t := by
    cases r; cases t; simp_all
  exact ext _ _ rfl (funext (recover_move x s))

structure Table where
  players : Block.Positive
  atoms : Block.Positive
  states : Block.Positive
  keys : Block.Positive
  start : Fin states.val
  ref : Fin states.val → Fin keys.val
  dict : Fin keys.val → Entry players.val atoms.val states.val

def compress (d : Bare.Table) : Table :=
  ⟨d.players,d.atoms,d.states,d.keys,d.start,d.ref,fun i => pack (d.dict i)⟩

def restore (d : Table) : Bare.Table :=
  ⟨d.players,d.atoms,d.states,d.keys,d.start,d.ref,fun i => unpack (d.dict i)⟩

def replaceRows (g : Bare.Game) (f : State (Bare.attach g) →
    Row g.players.val g.atoms.val (Bare.table g).states.val) : Bare.Table :=
  { Bare.table g with dict := f }

theorem exact_table (g : Bare.Game) :
    restore (compress (Bare.table g)) = Bare.table g :=
  congrArg (replaceRows g) (funext (recover_row (Bare.attach g)))

theorem comparison (g : Bare.Game) :
    let d := compress (Bare.table g)
    let y := Bare.expand (restore d)
    d.players = g.players ∧ Sets.Reduced y ∧
    ∃ (ok : y.Valid), ∃ R,
      (Bare.attach g).game.toModel.AlternatingBisimulation (y.system ok).toModel R ∧
      (∀ s, ∃ t, R s t) ∧ (∀ t, ∃ s, R s t) ∧ R g.start d.start := by
  have aux (f : State (Bare.attach g) →
      Row g.players.val g.atoms.val (Bare.table g).states.val)
      (e : f = row (Bare.attach g)) :
      let y := Bare.expand (replaceRows g f)
      Sets.Reduced y ∧ ∃ (ok : y.Valid), ∃ R,
        (Bare.attach g).game.toModel.AlternatingBisimulation (y.system ok).toModel R ∧
        (∀ s, ∃ t, R s t) ∧ (∀ t, ∃ s, R s t) ∧ R g.start (Bare.table g).start := by
    subst f
    exact ⟨reduced _,(Bare.comparison g).2.2.2.2.2⟩
  exact ⟨rfl,aux _ (funext (recover_row (Bare.attach g)))⟩

end ATL.Encoding.Listed.Forward.Common
