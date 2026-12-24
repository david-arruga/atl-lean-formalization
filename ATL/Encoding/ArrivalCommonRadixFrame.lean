import ATL.Encoding.ArrivalCommonRadixSelect

/-! The frame writer reads each of the four reversed product inputs.
It restores the source and prepends the exact instruction to any tail. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Select
open Stack Setup

def raw (p : Args) := Source.headers p.pre ++ putHeader (p.other+1) (Source.headers p.post)
def src (p : Args) (u : Word) := raw p ++ u
def chunk (rs : List Nat) (d : Nat) := Product.input rs d []

def boot (p : Args) (u v : Word) := st .pre (src p u) [] p.pre.length p.post.length
  p.index p.base (indexWidth p.domain) [] [] [] [] [] v

def loaded (p : Args) (u v : Word) := st .width (src p u) [] 0 0 0 0 (indexWidth p.domain)
  (chunk p.pre 0).reverse (chunk p.post 0).reverse
  (chunk (p.index::p.post) p.base).reverse (chunk (p.other::p.post) 0).reverse [true] v

def readTime (p : Args) := cost p.pre + (1 + ((p.index+1) + ((p.other+1) +
  (cost p.post + (1 + ((p.base+1) + ((raw p).length+1)))))))

theorem read (p : Args) (u v : Word) :
    Local.run prog (readTime p) (boot p u v) = loaded p u v := by
  have e : src p u = Source.headers p.pre ++ true ::
      putHeader p.other (Source.headers p.post ++ u) := by
    rw [src,raw,List.append_assoc,← putHeader_append]; rfl
  rw [boot,e,readTime,Local.add,prefixRun,Local.add prog 1]
  change Local.run prog _ (st .index (putHeader p.other (Source.headers p.post ++ u))
    (true::((Source.headers p.pre).reverse ++ [])) 0 p.post.length p.index p.base
    (indexWidth p.domain) (false::((factors p.pre).reverse ++ [])) [] [true] [true] [] v) = _
  rw [Local.add,indexRun,Local.add,otherRun,Local.add,suffixRun,Local.add prog 1]
  let hist := (Source.headers p.post).reverse ++ ((putHeader p.other []).reverse ++
    true::((Source.headers p.pre).reverse ++ []))
  change Local.run prog _ (st .base u hist 0 0 0 p.base (indexWidth p.domain)
    (false::false::((factors p.pre).reverse ++ [])) (false::((factors p.post).reverse ++ []))
    (false::((factors p.post).reverse ++ ((putHeader p.index []).reverse ++ [true])))
    (false::((factors p.post).reverse ++ ((putHeader p.other []).reverse ++ [true]))) [] v) = _
  have ge : hist = (raw p).reverse := by
    simp [hist,raw,putHeader,List.append_assoc,rev p.other (Source.headers p.post)]
  rw [Local.add,baseRun,ge,← List.length_reverse (as := raw p),restore,List.reverse_reverse]
  simp [loaded,src,chunk,Product.input,data_eq,factors,rev p.index (factors p.post),rev p.other (factors p.post),List.append_assoc,putHeader]

def pack : Word → Word
  | [] => []
  | b::t => true::b::pack t

theorem pack_append (l r : Word) : pack (l ++ r) = pack l ++ pack r := by
  induction l <;> simp [pack, *]

theorem pack_frame (l : Word) : RadixRow.frame l = pack l ++ [false] := by
  induction l <;> simp [pack,RadixRow.frame, *]

def point (f : Bank Word) (j : Part) (q : PC) (z o : Word) : Local.State PC :=
  ⟨q,setPart j {f with out := o} z⟩

theorem send (f : Bank Word) (j : Part) (z o : Word) :
    Local.run prog (2*z.length) (point f j (.send j) z o) =
      point f j (.send j) [] ((pack z).reverse ++ o) := by
  induction z generalizing o with
  | nil => rfl
  | cons d z ih =>
    rw [List.length_cons,Nat.mul_succ,Local.run,Local.run]
    have h : Local.step prog (Local.step prog (point f j (.send j) (d::z) o)) =
        point f j (.send j) z (d::true::o) := by cases j <;> rfl
    rw [h,ih]
    simp [pack,List.append_assoc]

variable (m p s x y o v : Word)
def emit (q : PC) := st q m [] 0 0 0 0 0 p s x y o v

theorem width (w : Nat) :
    Local.run prog (w+1) (st .width m [] 0 0 0 0 w p s x y o v) =
      emit m p s x y ((putHeader w []).reverse ++ o) v (.send .gap) := by
  induction w generalizing o with
  | zero => rfl
  | succ w ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::o)

theorem gapRun :
    Local.run prog (2*y.length+1) (emit m p s x y o v (.send .gap)) =
      emit m p s x [] ((pack y).reverse ++ o) v (.send .start) := by
  rw [Local.add]
  have h := send (emit m p s x y o v .done).data .gap y o
  change Local.run prog 1 (Local.run prog _ (point (emit m p s x y o v .done).data .gap (.send .gap) y o)) = _
  rw [h]
  rfl

theorem startRun :
    Local.run prog (2*x.length+1) (emit m p s x y o v (.send .start)) =
      emit m p s [] y ((pack x).reverse ++ o) v (.send .stride) := by
  rw [Local.add]
  have h := send (emit m p s x y o v .done).data .start x o
  change Local.run prog 1 (Local.run prog _ (point (emit m p s x y o v .done).data .start (.send .start) x o)) = _
  rw [h]
  rfl

theorem strideRun :
    Local.run prog (2*s.length+1) (emit m p s x y o v (.send .stride)) =
      emit m p [] x y ((pack s).reverse ++ o) v (.send .blocks) := by
  rw [Local.add]
  have h := send (emit m p s x y o v .done).data .stride s o
  change Local.run prog 1 (Local.run prog _ (point (emit m p s x y o v .done).data .stride (.send .stride) s o)) = _
  rw [h]
  rfl

theorem blocksRun :
    Local.run prog (2*p.length+1) (emit m p s x y o v (.send .blocks)) =
      emit m [] s x y (false::((pack p).reverse ++ o)) v (.reverse) := by
  rw [Local.add]
  have h := send (emit m p s x y o v .done).data .blocks p o
  change Local.run prog 1 (Local.run prog _ (point (emit m p s x y o v .done).data .blocks (.send .blocks) p o)) = _
  rw [h]
  rfl

theorem reverse :
    Local.run prog o.length (emit m [] [] [] [] o v .reverse) =
      emit m [] [] [] [] [] (o.reverse ++ v) .reverse := by
  induction o generalizing v with
  | nil => rfl
  | cons d o ih =>
    rw [List.length_cons,Local.run]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::v)

def drainTime := (2*y.length+1) + ((2*x.length+1) + ((2*s.length+1) + (2*p.length+1)))

theorem drain :
    Local.run prog (drainTime p s x y) (emit m p s x y o v (.send .gap)) =
      emit m [] [] [] [] (false::((pack (y ++ x ++ s ++ p)).reverse ++ o)) v .reverse := by
  rw [drainTime,Local.add,gapRun,Local.add,startRun,Local.add,strideRun,blocksRun]
  simp [pack_append,List.append_assoc]

def drainCost (a : Args) := drainTime (chunk a.pre 0).reverse (chunk a.post 0).reverse
  (chunk (a.index::a.post) a.base).reverse (chunk (a.other::a.post) 0).reverse

theorem chunks (rs : List Nat) (d : Nat) (r : Word) :
    Product.input rs d r = chunk rs d ++ r := by
  unfold chunk Product.input
  rw [data_eq,data_eq,List.append_assoc,List.cons_append,← putHeader_append,List.nil_append]

theorem assemble (a : Args) (u v : Word) :
    Local.run prog ((indexWidth a.domain+1) + drainCost a) (loaded a u v) =
      emit (src a u) [] [] [] [] (Source.frame a).reverse v .reverse := by
  rw [loaded,Local.add,width,drainCost,drain]
  have h : a.source = chunk a.pre 0 ++ (chunk a.post 0 ++
      (chunk (a.index::a.post) a.base ++ chunk (a.other::a.post) 0)) := by
    rw [Args.source,chunks,chunks a.post,chunks (a.index::a.post)]
    rfl
  rw [Source.frame,h,List.reverse_cons,rev _ (RadixRow.frame _) _,pack_frame]
  simp [List.append_assoc]

def steps (a : Args) := readTime a + (((indexWidth a.domain+1) + drainCost a) +
  (Source.frame a).length) + 1

def result (m v : Word) := emit m [] [] [] [] [] v .done

theorem complete (a : Args) (u v : Word) :
    Local.run prog (steps a) (boot a u v) = result (src a u) (Source.frame a ++ v) ∧
    ∀ t, prog.final (Local.run prog t (boot a u v)).pc = true ↔ steps a ≤ t := by
  apply Local.halt prog (y := emit (src a u) [] [] [] [] [] (Source.frame a ++ v) .reverse)
  · rw [Local.add,read,Local.add,assemble,← List.length_reverse (as := Source.frame a),reverse,
      List.reverse_reverse]
  · rfl
  · rfl
  · rfl

theorem physical (a : Args) (u v : Word) :
    Local.after prog (2*steps a) (Local.install (boot a u v)) =
      Local.install (result (src a u) (Source.frame a ++ v)) ∧
    ∀ t, Local.stopped prog (Local.after prog t (Local.install (boot a u v))).phase = true ↔
      2*steps a ≤ t :=
  Local.physical prog (complete a u v)

end ATL.Encoding.Listed.Forward.Common.Restricted.Select
