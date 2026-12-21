import ATL.Encoding.RelationSeedSize
import ATL.Encoding.RelationPrepareSpec

/-! No game decoder or list projection at the phase change. The two
label tapes and three unary counters move into the writer. Other fields
remain available to compile profile tests and the final lookup. -/
namespace ATL.Encoding.Listed.Relation.VM.Initial
open Forward RelationCheck Validation

variable {k p : Block.Positive} {q : Nat}

theorem dense_eq (X : Board k p q) (m : Fin k.val → Bool) :
    Seed.dense (table X m) = Streams.labels (Consumer.image (source X)) := by
  have g (i : Fin q) : Seed.field (table X m) i = (X.rows i).labels.toList := by
    apply List.ext_getElem
    · simp
    intro j h e
    have hj : j < p.val := by simpa using e
    simp only [Seed.field,List.getElem_map,List.getElem_finRange,table,Table.bit,prepare,
      Vector.getElem_ofFn,Vector.getElem_toList]
    change decide ((X.rows i).labels[j] = true) = (X.rows i).labels[j]
    simp
  unfold Seed.dense Seed.fields
  simp only [show Seed.field (table X m) = fun i => (X.rows i).labels.toList from funext g]
  simp only [Streams.labels,Streams.rows,List.flatMap_map]
  rfl

structure Side where
  agents : Physical.Tape
  width : Physical.Tape
  copy : Physical.Tape
  point : Physical.Tape
  menus : Physical.Tape
  dest : Physical.Tape

def keep (s : Local.System Unpack.PC) : Side :=
  ⟨s.tapes.player,s.tapes.width,s.tapes.dst,s.tapes.spent,s.tapes.usedAction,s.tapes.hits⟩

def launch (l r : Local.System Unpack.PC) : Local.System Seed.PC :=
  ⟨.fetch .start,{Stack.uniform (Physical.place []) with
    left := l.tapes.action, right := r.tapes.action, player := l.tapes.bits
    usedPlayer := r.tapes.bits, hits := l.tapes.usedPlayer}⟩

def left (z : Instance) := table (lhs z) (selected z)
def right (z : Instance) := table (rhs z) (selected z)
def input (z : Instance) :=
  launch (Prepare.prepared (source (lhs z))) (Prepare.prepared (source (rhs z)))

def elapsed (z : Instance) :=
  2*Seed.time z.left.states.val z.states.val z.left.atoms.val

def ready (z : Instance) := Local.install (Seed.result (left z) (right z) [])

theorem aligned (z : Instance) :
    input z = Local.install (Seed.launch z.left.states.val z.states.val z.left.atoms.val
      (Seed.dense (left z)) (Seed.dense (right z)) []) := by
  rw [left,right,dense_eq,dense_eq]
  rfl

theorem writer (z : Instance) :
    (Driver.localTape Seed.prog).First (input z) (elapsed z) (ready z) := by
  rw [aligned]
  exact Driver.localFirst _ (Seed.physical (left z) (right z) [])

theorem bound (z : Instance) :
    let B := (pair.bits z).length
    elapsed z ≤ 2*Seed.time B B B := by
  obtain ⟨x,y⟩ := Relation.both z
  exact Nat.mul_le_mul_left 2 (Seed.mono _ x.states y.states x.atoms)

end ATL.Encoding.Listed.Relation.VM.Initial
