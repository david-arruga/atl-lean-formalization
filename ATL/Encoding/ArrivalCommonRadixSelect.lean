import ATL.Encoding.ArrivalCommonRadixDirectory

/-! Request preparation from the original contiguous menu headers.
The caller supplies unary counts on either side of the selected player,
the action index, base and register width. The menu tape is restored.
Four stacks hold the four product inputs in reverse order. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Select
open Stack Op Pipeline.Finite

inductive Part where
  | gap | start | stride | blocks
  deriving Repr, DecidableEq

inductive PC where
  | pre | first | index | other | post | later | base | restore | width
  | send (j : Part) | tag (j : Part) | reverse | done
  deriving Repr, DecidableEq

noncomputable instance : Cover Part :=
  ⟨[.gap,.start,.stride,.blocks],by intro j; cases j <;> simp⟩

noncomputable instance : Cover PC :=
  ⟨[.pre,.first,.index,.other,.post,.later,.base,.restore,.width,.reverse,.done] ++
    Cover.all.map PC.send ++ Cover.all.map PC.tag,by
    intro q
    cases q with
    | send j => exact List.mem_append_left _ (List.mem_append_right _ (unary_mem PC.send j))
    | tag j => exact List.mem_append_right _ (unary_mem PC.tag j)
    | _ => simp⟩

def get (j : Part) (s : Bank α) : α :=
  match j with
  | .gap => s.spent
  | .start => s.hits
  | .stride => s.bits
  | .blocks => s.pending

def setPart (j : Part) (s : Bank α) (a : α) : Bank α :=
  match j with
  | .gap => {s with spent := a}
  | .start => {s with hits := a}
  | .stride => {s with bits := a}
  | .blocks => {s with pending := a}

def next : Part → PC
  | .gap => .send .start
  | .start => .send .stride
  | .stride => .send .blocks
  | .blocks => .reverse

def readOp (b : Bool) := { idle with menu := pop, left := push b }

def three (a : Bank Op) (b : Bool) :=
  { a with bits := push b, hits := push b, spent := push b }

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .pre,h =>
    if h.player.isSome then (.first,{ idle with player := pop, pending := push true })
    else (.index,{ readOp true with pending := push false, hits := push true, spent := push true })
  | .first,h =>
    let b := h.menu.getD false
    (if b then .first else .pre,{ readOp b with pending := push b })
  | .index,h =>
    if h.action.isSome then (.index,{ idle with action := pop, hits := push true })
    else (.other,{ idle with hits := push false, pending := push false })
  | .other,h =>
    let b := h.menu.getD false
    (if b then .other else .post,{ readOp b with spent := push b })
  | .post,h =>
    if h.right.isSome then (.later,three { idle with right := pop } true)
    else (.base,three idle false)
  | .later,h =>
    let b := h.menu.getD false
    (if b then .later else .post,three (readOp b) b)
  | .base,h =>
    if h.size.isSome then (.base,{ idle with size := pop, hits := push true })
    else (.restore,three idle false)
  | .restore,h =>
    match h.left with
    | some b => (.restore,{ idle with left := pop, menu := push b })
    | none => (.width,{ idle with out := push true })
  | .width,h =>
    if h.width.isSome then (.width,{ idle with width := pop, out := push true })
    else (.send .gap,{ idle with out := push false })
  | .send j,h =>
    match get j h with
    | some _ => (.tag j,{ idle with out := push true })
    | none => (next j,if j == .blocks then { idle with out := push false } else idle)
  | .tag j,h => (.send j,setPart j { idle with out := push ((get j h).getD false) } pop)
  | .reverse,h =>
    match h.out with
    | some b => (.reverse,{ idle with out := pop, dst := push b })
    | none => (.done,idle)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def st (q : PC) (m l : Word) (a c i b w : Nat) (p s x y o v : Word) : Local.State PC :=
  ⟨q,{ uniform [] with
      menu := m, left := l, player := unary a, right := unary c,
      action := unary i, size := unary b, width := unary w, pending := p,
      bits := s, hits := x, spent := y, out := o, dst := v }⟩

def factors : List Nat → Word
  | [] => []
  | r::rs => true :: putHeader r (factors rs)

theorem data_eq (rs : List Nat) (u : Word) :
    Product.data rs u = factors rs ++ false::u := by
  induction rs <;> simp [Product.data,factors, *,putHeader_append]

def cost : List Nat → Nat
  | [] => 0
  | r::rs => (r+2) + cost rs

theorem headers_cons (r : Nat) (rs : List Nat) (u : Word) :
    Source.headers (r::rs) ++ u = putHeader r (Source.headers rs ++ u) := by
  simp [Source.headers,← putHeader_append]

theorem rev (r : Nat) (u l : Word) :
    (putHeader r u).reverse ++ l = u.reverse ++ ((putHeader r []).reverse ++ l) := by
  have e : putHeader r u = putHeader r [] ++ u := by rw [← putHeader_append]; rfl
  rw [e,List.reverse_append,List.append_assoc]

variable (m l : Word) (a c i b w : Nat) (p s x y o v : Word)

theorem first (r : Nat) :
    Local.run prog (r+1) (st .first (putHeader r m) l a c i b w p s x y o v) =
      st .pre m ((putHeader r []).reverse ++ l) a c i b w
        ((putHeader r []).reverse ++ p) s x y o v := by
  induction r generalizing l p with
  | zero => rfl
  | succ r ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::l) (true::p)

theorem prefixRun (rs : List Nat) :
    Local.run prog (cost rs) (st .pre (Source.headers rs ++ m) l rs.length c i b w p s x y o v) =
      st .pre m ((Source.headers rs).reverse ++ l) 0 c i b w
        ((factors rs).reverse ++ p) s x y o v := by
  induction rs generalizing l p with
  | nil => rfl
  | cons r rs ih =>
    rw [headers_cons,cost,Local.add,List.length_cons,Local.run]
    change Local.run prog _ (Local.run prog (r+1)
      (st .first (putHeader r (Source.headers rs ++ m)) l rs.length c i b w
        (true::p) s x y o v)) = _
    rw [first,ih,factors,List.reverse_cons,List.append_assoc,rev r (factors rs)]
    simp [Source.headers,List.append_assoc]

theorem indexRun :
    Local.run prog (i+1) (st .index m l a c i b w p s x y o v) =
      st .other m l a c 0 b w (false::p) s ((putHeader i []).reverse ++ x) y o v := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::x)

theorem otherRun (r : Nat) :
    Local.run prog (r+1) (st .other (putHeader r m) l a c i b w p s x y o v) =
      st .post m ((putHeader r []).reverse ++ l) a c i b w p s x
        ((putHeader r []).reverse ++ y) o v := by
  induction r generalizing l y with
  | zero => rfl
  | succ r ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::l) (true::y)

theorem later (r : Nat) :
    Local.run prog (r+1) (st .later (putHeader r m) l a c i b w p s x y o v) =
      st .post m ((putHeader r []).reverse ++ l) a c i b w p
        ((putHeader r []).reverse ++ s) ((putHeader r []).reverse ++ x)
        ((putHeader r []).reverse ++ y) o v := by
  induction r generalizing l s x y with
  | zero => rfl
  | succ r ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::l) (true::s) (true::x) (true::y)

theorem suffixRun (rs : List Nat) :
    Local.run prog (cost rs) (st .post (Source.headers rs ++ m) l a rs.length i b w p s x y o v) =
      st .post m ((Source.headers rs).reverse ++ l) a 0 i b w p
        ((factors rs).reverse ++ s) ((factors rs).reverse ++ x)
        ((factors rs).reverse ++ y) o v := by
  induction rs generalizing l s x y with
  | nil => rfl
  | cons r rs ih =>
    rw [headers_cons,cost,Local.add,List.length_cons,Local.run]
    change Local.run prog _ (Local.run prog (r+1)
      (st .later (putHeader r (Source.headers rs ++ m)) l a rs.length i b w p
        (true::s) (true::x) (true::y) o v)) = _
    rw [later,ih,factors,List.reverse_cons,rev r (factors rs)]
    simp [Source.headers,List.append_assoc]

theorem baseRun :
    Local.run prog (b+1) (st .base m l a c i b w p s x y o v) =
      st .restore m l a c i 0 w p (false::s) ((putHeader b []).reverse ++ x) (false::y) o v := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::x)

theorem restore :
    Local.run prog (l.length+1) (st .restore m l a c i b w p s x y o v) =
      st .width (l.reverse ++ m) [] a c i b w p s x y (true::o) v := by
  induction l generalizing m with
  | nil => rfl
  | cons d l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ih (d::m)

end ATL.Encoding.Listed.Forward.Common.Restricted.Select
