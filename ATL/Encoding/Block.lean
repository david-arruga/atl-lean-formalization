import ATL.Encoding.Fields

/-! Exact prefix readers for finite sequences of fields. -/
namespace ATL.Encoding

structure Block (α : Type) where
  bits : α → Word
  read : Word → Option (α × Word)
  exactRead : ∀ w a r, read w = some (a, r) ↔ w = bits a ++ r

namespace Block
variable {α β : Type}

theorem roundTrip (c : Block α) (a : α) (r : Word) :
    c.read (c.bits a ++ r) = some (a, r) := (c.exactRead ..).mpr rfl

def transport (c : Block α) (pack : β → α) (unpack : α → β)
    (left : ∀ b, unpack (pack b) = b) (right : ∀ a, pack (unpack a) = a) : Block β where
  bits b := c.bits (pack b)
  read w := (c.read w).map fun (a, r) => (unpack a, r)
  exactRead w b r := by
    constructor
    · intro h
      obtain ⟨⟨a, t⟩, ha, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      rw [right]
      exact (c.exactRead ..).mp ha
    · rintro rfl
      simp [roundTrip, left]

def pair (c : Block α) (d : Block β) : Block (α × β) where
  bits x := c.bits x.1 ++ d.bits x.2
  read w := do
    let (a,t) ← c.read w
    let (b,r) ← d.read t
    some ((a,b),r)
  exactRead w x r := by
    rcases x with ⟨a,b⟩
    constructor
    · simp only [bind, Option.bind_eq_some_iff]
      rintro ⟨⟨u,t⟩,hu,⟨v,z⟩,hv,e⟩
      cases e
      dsimp only at hv ⊢
      rw [(c.exactRead ..).mp hu, (d.exactRead ..).mp hv, List.append_assoc]
    · rintro rfl
      simp [List.append_assoc, roundTrip]

/-- Split the numeric index directly. Using induction to inspect each successor
can revisit earlier entries on every recursive lookup. -/
def seq (c : Block α) : (n : Nat) → Block (Fin n → α)
  | 0 => {
      bits := fun _ => []
      read := fun w => some (fun i => Fin.elim0 i, w)
      exactRead := by
        intro w a r
        have h : (fun i : Fin 0 => Fin.elim0 (α := α) i) = a := funext fun i => Fin.elim0 i
        simp [h] }
  | n+1 => (c.pair (c.seq n)).transport
      (fun f => (f 0, fun i => f i.succ)) (fun x i => match i with
        | ⟨0,_⟩ => x.1
        | ⟨j+1,h⟩ => x.2 ⟨j,Nat.lt_of_succ_lt_succ h⟩)
      (fun _ => funext (Fin.cases rfl (fun _ => rfl))) (fun _ => rfl)

theorem seq_bits (c : Block α) (n : Nat) (f : Fin n → α) :
    (c.seq n).bits f = (List.finRange n).flatMap (fun i => c.bits (f i)) := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rw [seq, List.finRange_succ]
    simp [transport, pair, ih, List.flatMap_map, Function.comp_def]

def index (n : Nat) : Block (Fin n) where
  bits i := putIndex i []
  read := readIndex n
  exactRead w i r := by rw [readIndex_iff, ← putIndex_append, List.nil_append]

abbrev Positive := {n : Nat // 0 < n}

def readPositive (w : Word) : Option (Positive × Word) := do
  let (n,r) ← readHeader w
  if h : 0 < n then some (⟨n,h⟩,r) else none

def positive : Block Positive where
  bits n := putHeader n.val []
  read := readPositive
  exactRead w n r := by
    rw [← putHeader_append, List.nil_append]
    constructor
    · simp only [readPositive, bind, Option.bind_eq_some_iff]
      rintro ⟨⟨a,t⟩,ha,h⟩
      split at h
      · cases h
        exact (readHeader_iff ..).mp ha
      · contradiction
    · rintro rfl
      simp [readPositive, readHeader_putHeader, n.property]

end Block
end ATL.Encoding
