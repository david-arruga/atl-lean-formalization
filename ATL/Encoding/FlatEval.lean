import ATL.Encoding.FlatTable
import ATL.Encoding.WordBounds

/-! The validated evaluator reads successors from the original bits.
Row selection uses a numeric split, without recursion on a Fin proof. -/
namespace ATL.Encoding.FlatEval
open Block Instructions RegionPass RegionStack WordEval

variable {k p q : Nat}

def directory (start : Fin q) (k p : Nat) :
    (n : Nat) → Word → Option ((Fin n → GameRow k p q) × Word)
  | 0, w => some (fun i => Fin.elim0 i,w)
  | n+1, w => do
    let (a,t) ← FlatTable.row start k p w
    let (b,u) ← directory start k p n t
    some ((fun i => match i with
      | ⟨0,_⟩ => a
      | ⟨j+1,h⟩ => b ⟨j,Nat.lt_of_succ_lt_succ h⟩),u)

theorem directory_eq (start : Fin q) (n : Nat) (rows : Fin n → GameRow k p q) (w : Word) :
    directory start k p n (((rowBlock k p q).seq n).bits rows ++ w) = some (rows,w) := by
  induction n with
  | zero =>
    have e : rows = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    rw [e]; rfl
  | succ n ih =>
    let tail := fun i : Fin n => rows i.succ
    have e : ((rowBlock k p q).seq (n+1)).bits rows ++ w =
        (rows 0).bits ++ (((rowBlock k p q).seq n).bits tail ++ w) := List.append_assoc ..
    rw [e,directory,FlatTable.row_eq]
    simp only [bind,Option.bind_some,ih]
    congr 2
    exact funext (Fin.cases rfl fun _ => rfl)

def readFrame (w : Word) : Option (GameInput × Word) := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let (s,d) ← (index q.val).read c
  let (rows,e) ← directory s k.val p.val q.val d
  some (⟨k,p,q,s,rows,.atom ⟨0,p.property⟩⟩,e)

theorem readFrame_encode (x : GameInput) :
    readFrame (encodeGame x) = some (table x,putTree x.formula []) := by
  simp [readFrame,encodeGame,roundTrip,directory_eq,table]

def after (data : GameInput × Word) : Option Result := do
  let (x,payload) := data
  let ops ← load x.players.val x.atoms.val payload
  let [r] ← run x ops [] | none
  some ⟨atS r x.start,ops.length,r.sweeps,r.probes⟩

def compute (w : Word) : Nat × Option Result :=
  let check := GameCost.scan w
  (check.2,if GameCost.answer check then (readFrame w).bind after else none)

/-- The guard is essential. On unchecked inputs directory may skip
invalid fields and a failing lookup would use the start state. -/
theorem same_measure (w : Word) : compute w = measure w := by
  unfold compute WordEval.measure
  dsimp only
  split
  · rename_i h
    obtain ⟨x,hx⟩ := (GameScan.valid_iff w).mp ((GameCost.agrees w).symm.trans h)
    rw [hx,readFrame_encode,body,frame_encode]
    rfl
  · rfl

def check (w : Word) := (compute w).2.any Result.value

theorem correct (w : Word) : check w = modelCheck w := by
  rw [check,same_measure]
  exact WordEval.correct w

theorem cost (w : Word) :
    (compute w).1 ≤ w.length+1 ∧
    match (compute w).2 with
    | none => decodeGame w = none
    | some r => (compute w).1 ≤ w.length ∧ WordBounds.Limits w.length r ∧
        r.value = modelCheck w := by
  rw [same_measure]
  exact (WordBounds.all_words w).2

end ATL.Encoding.FlatEval
