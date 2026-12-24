import ATL.Encoding.ArrivalCommonRadixSource

/-! A functional pass over promised input. Skip the fixed-width table,
thread the exact row base and delay register widths until the last row.
No validation or physical time claim for this pass. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Source
open Block

structure Batch where
  make : Nat → Word
  limit : Nat
  tail : Word

def scan (k p q : Nat) : Nat → Nat → Word → Option Batch
  | 0,b,w => some ⟨fun _ => [],b,w⟩
  | n+1,b,w => do
    let (v,t) ← readMask p w
    let (d,u) ← (positive.seq k).read t
    let size := entries d
    let z ← scan k p q n (b+size) (u.drop (size*indexWidth q))
    return ⟨fun domain => program v.toList d b domain ++ z.make domain,z.limit,z.tail⟩

variable (x : GameInput)
def offset (l : List (State x)) := x.states.val + (l.map (degree x)).sum

def later (l : List (State x)) (u : Word) :=
  (l.flatMap fun s => (x.rows s).bits) ++ u

def batch (l : List (State x)) (u : Word) : Batch :=
  ⟨fun domain => l.flatMap fun s =>
    program (x.rows s).labels.toList (x.rows s).menus (Direct.base x s) domain,
    x.game.copies.length,u⟩

theorem at_head (l : List (State x)) (s : State x) (t : List (State x))
    (h : List.finRange x.states.val = l ++ s::t) :
    offset x l = Direct.base x s := by
  have g : l.length < (List.finRange x.states.val).length := by rw [h]; simp
  have e := List.getElem_finRange g
  have eq : (List.finRange x.states.val)[l.length] = s := by
    simp [h]
  rw [eq] at e
  have hlen : s.val = l.length := congrArg Fin.val e
  rw [Direct.base,h,hlen,List.take_left]
  rfl

theorem scan_eq (l t : List (State x)) (u : Word)
    (h : List.finRange x.states.val = l ++ t) :
    scan x.players.val x.atoms.val x.states.val t.length (offset x l) (later x t u) =
      some (batch x t u) := by
  induction t generalizing l with
  | nil =>
    rw [List.append_nil] at h
    subst l
    have e : offset x (List.finRange x.states.val) = x.game.copies.length := by
      rw [FiniteCGS.length_copies,GameBounds.count_eq]; rfl
    rw [e]; rfl
  | cons s t ih =>
    have step := ih (l ++ [s]) (by simpa using h)
    have add : offset x (l ++ [s]) = offset x l + degree x s := by
      simp [offset,Nat.add_assoc]
    rw [add] at step
    have d : ((tableBlock x.states.val (x.rows s).menus).bits (x.rows s).next ++
        later x t u).drop (degree x s*indexWidth x.states.val) = later x t u := by
      unfold degree
      rw [← tableBlock_length (x.rows s).menus (x.rows s).next,List.drop_left]
    have w : later x (s::t) u = (x.rows s).bits ++ later x t u := by
      simp [later,List.append_assoc]
    rw [w,List.length_cons,scan,GameRow.bits]
    simp only [List.append_assoc,readMask_append,bind,Option.bind_some,roundTrip]
    rw [d,step]
    simp only [Option.bind_some,at_head x l s t h,batch,List.flatMap_cons]
    rfl

def allRows := (List.finRange x.states.val).flatMap (RadixRow.commands x)

theorem whole (u : Word) :
    let l := List.finRange x.states.val
    (scan x.players.val x.atoms.val x.states.val x.states.val x.states.val (later x l u)).map
      (fun z => (z.make z.limit,z.tail)) =
      some ((allRows x).flatMap RadixRow.code,u) := by
  intro l
  have h := scan_eq x [] l u (by simp [l])
  rw [show l.length = x.states.val by simp [l],show offset x [] = x.states.val by simp [offset]] at h
  rw [h]
  simp only [Option.map_some,batch,stream,allRows,List.flatMap_assoc]
  rfl

def extract (w : Word) : Option (Word × Word) := do
  let (k,a) ← positive.read w
  let (p,b) ← positive.read a
  let (q,c) ← positive.read b
  let (_,r) ← (index q.val).read c
  (scan k.val p.val q.val q.val q.val r).map fun z => (z.make z.limit,z.tail)

theorem extract_eq (g : Bare.Game) (u : Word) :
    extract (Bare.bits g ++ u) =
      some ((allRows (Bare.attach g)).flatMap RadixRow.code,u) := by
  simp only [extract,Bare.bits,List.append_assoc,bind,Option.bind_some,roundTrip,seq_bits]
  exact whole (Bare.attach g) u

def dictionaryBits (g : Bare.Game) :=
  let d := compact g
  (directory d.players d.atoms d.states d.keys).bits d.dict

theorem dictionary_eq (g : Bare.Game) :
    (allRows (Bare.attach g)).flatMap RadixRow.bits = dictionaryBits g := by
  simp only [allRows,List.flatMap_assoc,RadixRow.row_eq]
  rfl

theorem link (g : Bare.Game) (u : Word) :
    let cs := allRows (Bare.attach g)
    extract (Bare.bits g ++ u) = some (cs.flatMap RadixRow.code,u) ∧
    Local.after RadixRow.machine (2*RadixRow.steps cs) (Local.install (RadixRow.boot cs)) =
      Local.install (RadixRow.result (dictionaryBits g)) ∧
    ∀ t, Local.stopped RadixRow.machine
      (Local.after RadixRow.machine t (Local.install (RadixRow.boot cs))).phase = true ↔
      2*RadixRow.steps cs ≤ t :=
  ⟨extract_eq g u,RadixRow.physical _ _ (dictionary_eq g)⟩

end ATL.Encoding.Listed.Forward.Common.Restricted.Source
