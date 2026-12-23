import ATL.Encoding.ArrivalCommonStrideBits

/-! A finite controller for a prepared cell. The two binary fields arrive
most significant bit first. The unary block and item counters have separate
stacks. Each selected item supplies one mark for the wire header. One jump adds the gap in a single register pass. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stride
open Stack Op

inductive PC where
  | setup | block | item | scan (send carry : Bool) | back (send : Bool)
  | reset | flip | header | done
  deriving Repr, DecidableEq

open Pipeline.Finite in
noncomputable instance : Cover PC :=
  ⟨[.setup,.block,.item,.scan false false,.scan false true,.scan true false,
    .scan true true,.back false,.back true,.reset,.flip,.header,.done],by
    intro q
    cases q with
    | scan s c => cases s <;> cases c <;> simp
    | back s => cases s <;> simp
    | _ => simp⟩

/-- bits/dst hold the address and gap, left/right hold reversed work.
hits saves the old address until its high bit can be copied first. -/
def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .setup,h =>
    match h.left,h.right with
    | some x,some y => (.setup,{ idle with
        left := pop, right := pop, bits := push x, dst := push y })
    | _,_ => (.block,idle)
  | .block,h =>
    if h.menu.isSome then (.item,{ idle with menu := pop }) else (.flip,idle)
  | .item,h =>
    if h.width.isSome then (.scan true true,{ idle with width := pop, spent := push true, size := push true })
    else (.scan false false,idle)
  | .scan s c,h =>
    match h.bits,h.dst with
    | some x,some y => (.scan s (carry s x y c),
        { idle with
          bits := pop, dst := pop, hits := push x,
          left := push (bit (digit s x y c)), right := push y })
    | _,_ => (.back s,idle)
  | .back s,h =>
    match h.left,h.right,h.hits with
    | some x,some y,some v => (.back s,{ idle with
        left := pop, right := pop, hits := pop,
        bits := push x, dst := push y, out := if s then push v else keep })
    | _,_,_ => (if s then .item else .reset,idle)
  | .reset,h =>
    if h.spent.isSome then (.reset,{ idle with spent := pop, width := push true })
    else (.block,idle)
  | .flip,h =>
    match h.out with
    | some v => (.flip,{ idle with out := pop, hits := push v })
    | none => (.header,{ idle with hits := push false })
  | .header,h =>
    if h.size.isSome then (.header,{ idle with size := pop, hits := push true })
    else (.done,idle)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def st (q : PC) (m n w p : Nat) (a g l r h o : Word) : Local.State PC :=
  ⟨q,{ uniform [] with
    size := unary m, menu := unary n, width := unary w, spent := unary p,
    bits := a, dst := g, left := l, right := r, hits := h, out := o }⟩

def ready (q : PC) (m n w p b x y : Nat) (o : Word) :=
  st q m n w p (reg b x) (reg b y) [] [] [] o

def start (n w b x y : Nat) :=
  st .setup 0 n w 0 [] [] (reg b x).reverse (reg b y).reverse [] []

def finish (w b x y : Nat) (v : Word) :=
  st .done 0 0 w 0 (reg b x) (reg b y) [] [] v []

end ATL.Encoding.Listed.Forward.Common.Restricted.Stride
