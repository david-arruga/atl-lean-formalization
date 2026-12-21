import ATL.Encoding.ArrivalRowTranslation

/-! A continuous directory pass over validated game rows, starting
immediately after the start identifier. The query stays on the input
stack. Destination bits and dictionary bits have separate outputs. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Stack Op

structure Aux (α : Type) where
  input : α
  refs : α
  rows : α
  mask : α
  agents : α
  width : α
  used : α
  product : α
  temp : α
  acc : α
  deriving Repr, DecidableEq

def idleAux : Aux Op := ⟨keep,keep,keep,keep,keep,keep,keep,keep,keep,keep⟩

def topAux (a : Aux Word) : Aux (Option Bool) :=
  ⟨a.input.head?,a.refs.head?,a.rows.head?,a.mask.head?,a.agents.head?,
    a.width.head?,a.used.head?,a.product.head?,a.temp.head?,a.acc.head?⟩

def applyAux (a : Aux Word) (z : Aux Op) : Aux Word :=
  ⟨update z.input a.input,update z.refs a.refs,update z.rows a.rows,
    update z.mask a.mask,update z.agents a.agents,update z.width a.width,
    update z.used a.used,update z.product a.product,update z.temp a.temp,update z.acc a.acc⟩

inductive PC where
  | next | labels | mask | width | restore | player | digit | copy
  | back | erase | move | reset | dest | invoke (q : RowMachine.PC) | done | fault
  deriving Repr, DecidableEq

def put (b : Bool) : RowMachine.Deck Op := RowMachine.liftCore { idle with menu := push b }

def rule (q : PC) (h : Aux (Option Bool)) (d : RowMachine.Deck (Option Bool)) :
    PC × Aux Op × RowMachine.Deck Op :=
  let hold := RowMachine.waitOp
  let fault := (PC.fault,idleAux,hold)
  match q with
  | .next =>
    if h.rows.isSome then (.labels,{ idleAux with rows := pop },hold) else (.done,idleAux,hold)
  | .labels =>
    match h.mask,h.input with
    | none,_ => (.mask,idleAux,hold)
    | some _,some b => (.labels,{ idleAux with input := pop, mask := pop, used := push true },
        { hold with result := push b })
    | _,_ => fault
  | .mask =>
    if h.used.isSome then (.mask,{ idleAux with mask := push true, used := pop },hold)
    else (.width,idleAux,hold)
  | .width =>
    if h.width.isSome then
      (.width,{ idleAux with width := pop, used := push true, product := push true },hold)
    else (.restore,idleAux,hold)
  | .restore =>
    if h.used.isSome then (.restore,{ idleAux with width := push true, used := pop },hold)
    else (.player,idleAux,hold)
  | .player =>
    if h.agents.isSome then (.digit,{ idleAux with agents := pop, used := push true },hold)
    else (.reset,idleAux,hold)
  | .digit =>
    match h.input with
    | some true => (.copy,{ idleAux with input := pop },put true)
    | some false => (.erase,{ idleAux with input := pop },put false)
    | none => fault
  | .copy =>
    if h.product.isSome then
      (.copy,{ idleAux with product := pop, temp := push true, acc := push true },hold)
    else (.back,idleAux,hold)
  | .back =>
    if h.temp.isSome then (.back,{ idleAux with temp := pop, product := push true },hold)
    else (.digit,idleAux,hold)
  | .erase =>
    if h.product.isSome then (.erase,{ idleAux with product := pop },hold)
    else (.move,idleAux,hold)
  | .move =>
    if h.acc.isSome then (.move,{ idleAux with acc := pop, product := push true },hold)
    else (.player,idleAux,hold)
  | .reset =>
    if h.used.isSome then (.reset,{ idleAux with agents := push true, used := pop },hold)
    else (.dest,idleAux,hold)
  | .dest =>
    match h.product,h.input with
    | none,_ => (.invoke .duplicate,idleAux,hold)
    | some _,some b => (.dest,{ idleAux with product := pop, input := pop, refs := push b },hold)
    | _,_ => fault
  | .invoke pc =>
    if pc == .done then (.next,idleAux,hold) else
      let z := RowMachine.rule pc d
      (.invoke z.1,idleAux,z.2)
  | .done => (.done,idleAux,hold)
  | .fault => fault

structure State where
  pc : PC
  aux : Aux Word
  data : RowMachine.Deck Word
  deriving Repr, DecidableEq

def step (x : State) : State :=
  let z := rule x.pc (topAux x.aux) (RowMachine.read x.data)
  ⟨z.1,applyAux x.aux z.2.1,RowMachine.issue x.data z.2.2⟩

def run : Nat → State → State
  | 0,x => x
  | n+1,x => run n (step x)

theorem add (m n : Nat) (x : State) :
    run (m+n) x = run n (run m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,run,ih]

def aux (i r : Word) (n p k d b m t a : Nat) : Aux Word :=
  ⟨i,r,unary n,unary p,unary k,unary d,unary b,unary m,unary t,unary a⟩

def st (q : PC) (i r s c w o : Word) (n p k d b m t a : Nat) : State :=
  ⟨q,aux i r n p k d b m t a,⟨{ uniform [] with menu := s },[],c,[],w,o⟩⟩

end ATL.Encoding.Listed.Forward.Feed
