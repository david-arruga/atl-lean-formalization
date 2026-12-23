import ATL.Encoding.ArrivalCommonStrideOperands

/-! Run both padded conversions and erase their unary arguments before
starting the framed register machine. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Setup
open Stack

def field (u v : Nat) := (Stride.reg (indexWidth u) v).reverse

theorem convert (f : Bool) (d : Bank Word) (u v : Nat) (h : v < u) :
    Local.run prog (Gauge.addressTime u v+1) (conv f (Gauge.seed d u v)) =
      ⟨if f then .convert false .loop else .drain,
        pads f (Gauge.st d .done v 0 (field u v) [] 0 []).data⟩ := by
  rw [Local.add prog (Gauge.addressTime u v),
    Local.segment (Gauge.prog .address) prog (conv f) (conv_step f) (Gauge.address d u v h)]
  have e : field u v = Tags.field u (Wire.Pull.Header.build v) :=
    (Stride.wire ⟨v,h⟩).trans (Tags.field_eq ⟨v,h⟩).symm
  rw [e]
  cases f <;> rfl

theorem drain (a g : Word) (n w x y : Nat) :
    Local.run prog (x+y) ⟨.drain,bank [] a g n w x y⟩ =
      ⟨.drain,bank [] a g n w 0 0⟩ := by
  induction x with
  | zero =>
    rw [Nat.zero_add]
    induction y with
    | zero => rfl
    | succ y ih => exact ih
  | succ x ih =>
    rw [Nat.succ_add]
    exact ih

def prepare (p : Args) :=
  p.work + (Gauge.addressTime p.domain p.x+1) +
    (Gauge.addressTime p.domain p.y+1) + (p.x+p.y) + 1

def target (p : Args) : Stride.Plan :=
  ⟨p.n,p.w,indexWidth p.domain,p.x,p.y⟩

theorem prepared (p : Args) (hx : p.x < p.domain) (hy : p.y < p.domain) :
    Local.run prog (prepare p) p.start = send (target p).input := by
  let a := field p.domain p.x
  let g := field p.domain p.y
  let d := fun v => bank [] v p.pad p.n p.w p.x p.y
  have one : Local.run prog (Gauge.addressTime p.domain p.x+1)
      ⟨.convert true .loop,d p.pad⟩ = ⟨.convert false .loop,d a⟩ :=
    convert true (pads true (d p.pad)) p.domain p.x hx
  have two : Local.run prog (Gauge.addressTime p.domain p.y+1)
      ⟨.convert false .loop,d a⟩ = ⟨.drain,bank [] a g p.n p.w p.x p.y⟩ :=
    convert false (pads false (d a)) p.domain p.y hy
  rw [prepare,Local.add prog _ 1,Local.add prog _ (p.x+p.y),
    Local.add prog _ (Gauge.addressTime p.domain p.y+1),Local.add prog p.work,products]
  change Local.run prog 1 (Local.run prog _ (Local.run prog _ (Local.run prog _
    ⟨.convert true .loop,d p.pad⟩))) = _
  rw [one,two,drain]
  rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Setup
