import ATL.Encoding.ArrivalCommonStrideSetup

/-! Initial data are unary radix lists, a selected index, a predecessor
arity and a base, with two blank padded registers. No product, address,
gap or profile is supplied. The suffix factors are supplied three times. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Setup
open Stack

def bank (u a g : Word) (n w x y : Nat) : Bank Word :=
  { uniform [] with
    player := u, action := a, right := g, size := unary n,
    spent := unary w, hits := unary x, menu := unary y }

def stage (j : Job) (u a g : Word) (n w x y : Nat) : Local.State PC :=
  ⟨.product j .init,bank u a g n w x y⟩

theorem call (j : Job) (f : Bank Word) (rs : List Nat) (d : Nat) (u : Word) :
    Local.run prog (Product.time rs d+1)
      (mul j (Product.st f .init (Product.input rs d u) 0 0 0)) =
      ⟨next j,route j (Product.st f .done u (rs.prod+d) 0 0).data⟩ := by
  rw [Local.add prog (Product.time rs d),
    Local.segment Product.prog prog (mul j) (mul_step j) (Product.complete f u rs d)]
  rfl

structure Args where
  pre : List Nat
  post : List Nat
  index : Nat
  other : Nat
  base : Nat
  domain : Nat
  deriving Repr, DecidableEq

namespace Args
variable (p : Args)
def n := p.pre.prod
def w := p.post.prod
def x := p.index*p.w + p.base
def y := p.other*p.w
def pad := List.replicate (indexWidth p.domain) false
def source :=
  Product.input p.pre 0 (Product.input p.post 0
    (Product.input (p.index::p.post) p.base (Product.input (p.other::p.post) 0 [])))
def work :=
  (Product.time p.pre 0+1) + (Product.time p.post 0+1) +
  (Product.time (p.index::p.post) p.base+1) + (Product.time (p.other::p.post) 0+1)
def start := stage .blocks p.source p.pad p.pad 0 0 0 0
end Args

theorem products (p : Args) :
    Local.run prog p.work p.start =
      ⟨.convert true .loop,bank [] p.pad p.pad p.n p.w p.x p.y⟩ := by
  let f := bank [] p.pad p.pad
  let g := Product.input (p.other::p.post) 0 []
  let a := Product.input (p.index::p.post) p.base g
  let w := Product.input p.post 0 a
  have b1 : Local.run prog (Product.time p.pre 0+1) p.start =
      stage .span w p.pad p.pad p.n 0 0 0 :=
    call .blocks (route .blocks (f 0 0 0 0)) p.pre 0 w
  have b2 : Local.run prog (Product.time p.post 0+1) (stage .span w p.pad p.pad p.n 0 0 0) =
      stage .origin a p.pad p.pad p.n p.w 0 0 :=
    call .span (route .span (f p.n 0 0 0)) p.post 0 a
  have b3 : Local.run prog (Product.time (p.index::p.post) p.base+1)
      (stage .origin a p.pad p.pad p.n p.w 0 0) =
      stage .gap g p.pad p.pad p.n p.w p.x 0 := by
    have e := call .origin (route .origin (f p.n p.w 0 0)) (p.index::p.post) p.base g
    rw [List.prod_cons] at e
    exact e
  rw [Args.work,Local.add,Local.add prog _ (Product.time (p.index::p.post) p.base+1),
    Local.add prog (Product.time p.pre 0+1),b1,b2,b3]
  have e := call .gap (f p.n p.w p.x 0) (p.other::p.post) 0 []
  rw [List.prod_cons] at e
  exact e

end ATL.Encoding.Listed.Forward.Common.Restricted.Setup
