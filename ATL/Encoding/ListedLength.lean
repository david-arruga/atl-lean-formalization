import ATL.Encoding.ListedWire

/-! Exact layout of the binary source. The outer unary list length charges
one bit per proposal. Each proposal length charges another terminator and
one bit per membership, even before its fixed-width identifiers. -/
namespace ATL.Encoding.Listed.Wire
variable {k p q : Nat}

theorem proposal_length (xs : List (Fin q)) :
    ((Field.dest q).list.bits xs).length = 1 + xs.length * (1 + indexWidth q) := by
  have aux : (xs.flatMap (Field.dest q).bits).length = xs.length * indexWidth q := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp [Field.dest, Block.index, putIndex_length, Nat.add_comm]
  change (putHeader xs.length [] ++ xs.flatMap (Field.dest q).bits).length = _
  rw [List.length_append, putHeader_length, aux, Nat.mul_add, Nat.mul_one]
  simp only [List.length_nil]
  omega

theorem menu_length (m : Menu q) :
    ((menu q).bits m).length = 1 + 2*m.val.length + mass m.val * (1 + indexWidth q) := by
  have aux (xs : List (List (Fin q))) :
      (xs.flatMap (Field.dest q).list.bits).length = xs.length + mass xs * (1 + indexWidth q) := by
    unfold mass
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, proposal_length, ih, List.length_cons,
        List.map_cons, List.sum_cons, Nat.add_mul]
      omega
  change (putHeader m.val.length [] ++ m.val.flatMap (Field.dest q).list.bits).length = _
  rw [List.length_append, putHeader_length, aux]
  simp only [List.length_nil]
  omega

theorem row_length (r : Row k p q) (hp : 0 < p) :
    ((row k p q hp).bits r).length =
      p + k + 2 * choices r.menus + r.weight * (1 + indexWidth q) := by
  let m := fun a => (⟨r.moves a, r.positive a⟩ : Menu q)
  have aux (as : List (Fin k)) :
      (as.flatMap fun a => (menu q).bits (m a)).length =
        as.length + 2 * (as.map fun a => (r.menus a).val).sum +
          (as.map fun a => mass (r.moves a)).sum * (1 + indexWidth q) := by
    induction as with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, menu_length, ih, List.length_cons,
        List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mul]
      change 1 + 2 * (r.menus a).val + mass (r.moves a) * (1 + indexWidth q) + _ = _
      omega
  change (r.labels.toList ++ (List.finRange k).flatMap fun a => (menu q).bits (m a)).length = _
  rw [List.length_append, Vector.length_toList, aux, List.length_finRange]
  unfold choices Row.weight
  omega

theorem rows_length (x : Source) :
    ((rows x.players x.atoms x.states).bits x.rows).length =
      x.states.val * (x.atoms.val + x.players.val) + 2*x.menuEntries +
      x.memberships * (1 + indexWidth x.states.val) := by
  unfold rows Field.directory Source.menuEntries Source.memberships Source.total
  dsimp only
  have h : x.states.val * (x.atoms.val + x.players.val) =
      (List.finRange x.states.val).length * (x.atoms.val + x.players.val) := by simp
  rw [h]
  clear h
  generalize List.finRange x.states.val = ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.flatMap_cons, List.length_append, row_length, ih, List.length_cons, Nat.succ_mul ss.length,
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mul (x.rows s).weight]
    omega

theorem length (x : Source) :
    (encode x).length = x.framing + x.states.val * (x.atoms.val + x.players.val) +
      2*x.menuEntries + x.memberships * (1 + indexWidth x.states.val) := by
  simp only [encode, frame, prefixOf, Field.positive, Field.dest, Block.positive, Block.index,
    List.length_append, putHeader_length, putIndex_length, rows_length, putTree_length,
    List.length_nil, Source.framing]
  omega

structure Fits (x : Source) (B : Nat) : Prop where
  framing : x.framing ≤ B
  states : x.states.val ≤ B
  players : x.players.val ≤ B
  atoms : x.atoms.val ≤ B
  width : indexWidth x.states.val ≤ B
  menus : x.menuEntries ≤ B
  memberships : x.memberships ≤ B
  directory : x.states.val * x.players.val ≤ B
  labels : x.states.val * x.atoms.val ≤ B

theorem fits (x : Source) : Fits x (encode x).length := by
  rw [length, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  constructor <;> unfold Source.framing <;> omega

theorem decoded {w : Word} {x : Source} (h : decode w = some x) : Fits x w.length := by
  rw [(decode_iff ..).mp h]
  exact fits x

end ATL.Encoding.Listed.Wire
