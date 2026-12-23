import ATL.Encoding.ArrivalCommonRestricted

/-! Build the shared field at most once and produce only non-singleton
inline menus. There is no intermediate plain row in these definitions. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted
variable (x : GameInput) (s : State x)

def choose :=
  (List.finRange x.players.val).find? fun a => x.game.moveCount s a == 1

def common :=
  match choose x s with
  | none => []
  | some a => cell x s a ⟨0,x.game.moves_pos s a⟩

def inlineMenu (a : Player x) :=
  if x.game.moveCount s a = 1 then []
  else (List.finRange _).map (cell x s a)

def build : Entry x.players.val x.atoms.val x.game.copies.length :=
  ⟨(x.rows s).labels,common x s,inlineMenu x s⟩

theorem choose_eq : choose x s = select (row x s) := by
  simp only [choose,select,arity_eq]

theorem common_eq : common x s = (entry x s).targets := by
  unfold common
  cases h : choose x s with
  | none =>
    have e := (choose_eq x s).symm.trans h
    simp [entry,pack,e]
  | some a =>
    have one : x.game.moveCount s a = 1 := by
      unfold choose at h
      have e := List.find?_some h
      exact beq_iff_eq.mp e
    dsimp only
    erw [cell_eq x s a,singleton x s a one,entry,shared x s a one]

theorem inline_eq (a : Player x) : inlineMenu x s a = (entry x s).slots a := by
  rw [inlineMenu,entry,slot]
  simp only [row,funext (cell_eq x s a)]

theorem build_eq : build x s = entry x s := by
  unfold build
  rw [common_eq,funext (inline_eq x s)]
  rfl

def table (g : Bare.Game) : Table :=
  let y := Bare.attach g
  ⟨g.players,g.atoms,⟨y.game.copies.length,List.length_pos_of_mem
    (y.game.mem_copies (.start y.start))⟩,g.states,Direct.first y,
    Direct.references y,build y⟩

theorem table_eq (g : Bare.Game) : table g = compact g := by
  let y := Bare.attach g
  simp only [table,Direct.first_eq,Direct.references_eq,funext (build_eq (Bare.attach g))]
  rfl

def write (w : Word) : Option (Word × Word) :=
  (Bare.readGame w).map fun (g,r) => (encode (table g),r)

theorem write_eq (g : Bare.Game) (s : Word) :
    write (Bare.bits g ++ s) = some (encode (compact g),s) := by
  rw [write,(Bare.readGame_iff ..).mpr rfl]
  simp only [Option.map_some,table_eq]

end ATL.Encoding.Listed.Forward.Common.Restricted
