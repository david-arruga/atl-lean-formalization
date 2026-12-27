import ATL.Complexity.SparseTokens

/-! Compact sparse names before entering the numbered writer. The
auxiliary addresses are bounded by the number of records. -/
namespace ATL.Complexity.Sparse
open Encoding Block.Paper SingleArena
variable {k : Nat}

def field (xs : List Word) (v : Word) : Word :=
  if v.isEmpty then []
  else if v.head?.getD false then [false,false,false] ++ putIndex (slot xs v).succ []
  else if v.tail.isEmpty then [false,false,false] ++ putIndex (0 : Fin (xs.length+2)) []
  else v.tail

theorem layout (xs : List Word) (f : Expr (Fin k) Word) :
    (tokens f).flatMap (field xs) = putTree (wire (rename (addr xs) f)) [] := by
  have glue (g : InputFormula k (xs.length+2)) (v : Word) : putTree g v = putTree g [] ++ v :=
    by simp only [← putTree_append,List.nil_append]
  induction f with
  | atom a => simp [tokens,field,putTree,wire,rename,addr]
  | bot => simp [tokens,field,putTree,wire,rename]
  | imp f g ih jh | «until» _ f g ih jh =>
    rw [tokens,List.flatMap_cons,List.flatMap_append,ih,jh,rename,wire,putTree]
    rw [glue (wire (rename (addr xs) f)) (putTree (wire (rename (addr xs) g)) [])]
    simp [field,LiteralMachine.arrow,BlockWriter.u]
  | next _ f ih | always _ f ih =>
    rw [tokens,List.flatMap_cons,ih,rename,wire,putTree]
    simp [field,BlockWriter.x,BlockWriter.g]

open ATSPromise
noncomputable def compress (w : Word) :=
  let xs := records (Count.rest w)
  putHeader (Count.amount w) (putHeader (xs.length+2) (xs.flatMap (field xs)))

theorem compress_eq (f : Expr (Fin k) Word) :
    compress (raw f) = BlockWriter.Primitive.inputWord (compact f) := by
  have a := Count.fields (readHeader_putHeader k (packets (tokens f)))
  dsimp only [compress,raw,BlockWriter.Primitive.inputWord,encodeFormula,putFormula,compact]
  rw [a.1,a.2,complete,List.flatMap_append,layout]
  simp [field,table]

open ATSRetained.Family
variable {X : Type} {C : Context X} {xs : X → List Word} {w : X → Word}

theorem emptyBit (u : Emit C w) : Bit C (fun i => (w i).isEmpty) := by
  have a (v : Word) : v[0]?.isNone = v.isEmpty := by cases v <;> rfl
  simpa only [a] using lookup u (constant C 0) Option.isNone

theorem emitField (h : ArrayOf C id xs) (u : Emit C w) :
    Emit C (fun i => field (xs i) (w i)) := by
  have j := ATSCell.cut (constant C 1) u
  have t : Emit C (fun i => (w i).tail) := by simpa only [List.drop_one] using j
  have bit : Bit C (fun i => (w i).head?.getD false) := by
    have a (v : Word) : v[0]? = v.head? := by cases v <;> rfl
    simpa only [ATSCell.bit,a] using ATSCell.bitRead u (constant C 0)
  have zero := Address.emit (i:=fun i => (0 : Fin ((xs i).length+2)))
    (plus (ATSRetained.Family.length h) (constant C 2)) (constant C 0)
  exact branch (emptyBit u) (fixed _ _)
    (branch bit (append (fixed _ _) (atomField h u))
      (branch (emptyBit t) (append (fixed _ _) zero) t))

theorem compressEmit (h : Emit C w) : Emit C (fun i => compress (w i)) := by
  obtain ⟨_,_,a,t⟩ := Count.read h
  have p := extract t
  have n := ATSRetained.Family.length p
  let vs := fun i => records (Count.rest (w i))
  have b : Emit C (fun i => (vs i).flatMap (field (vs i))) := by
    apply each (code:=id) (xs:=vs) p (f:=fun i => field (vs i))
    exact emitField (C:=extend n) (xs:=fun z => vs z.1)
      (w:=fun z => (vs z.1).get z.2) (lift n p) (current (xs:=vs) (code:=id) p)
  exact BlockWriter.Primitive.headerEmit a
    (BlockWriter.Primitive.headerEmit (plus n (constant C 2)) b)

end ATL.Complexity.Sparse
