import ATL.Encoding.ArrivalCommonRadixRequest

/-! Locate the first singleton on the original menu tape. Use the
remaining player count as a hard boundary even when the following
table starts with a singleton-looking bit pattern. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Seek
open Stack Op Pipeline.Finite

inductive PC where
  | look | test | skip | back (found : Bool) | clear | literal | base | width
  | call (q : Select.PC) | ready | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.look,.test,.skip,.back true,.back false,.clear,.literal,.base,.width,.ready,.done] ++
    Cover.all.map PC.call,by
    intro q
    cases q with
    | call j => exact List.mem_append_right _ (unary_mem PC.call j)
    | back b => cases b <;> simp
    | _ => simp⟩

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .look,h =>
    if h.right.isSome then (.test,{ Select.readOp true with right := pop })
    else (.back false,idle)
  | .test,h =>
    if h.menu.getD false then (.skip,Select.readOp true)
    else (.back true,Select.readOp false)
  | .skip,h =>
    if h.menu.getD false then (.skip,Select.readOp true)
    else (.look,{ Select.readOp false with player := push true })
  | .back ok,h =>
    match h.left with
    | some b => (.back ok,{ idle with left := pop, menu := push b })
    | none => (if ok then .call .pre else .clear,idle)
  | .clear,h =>
    if h.player.isSome then (.clear,{ idle with player := pop })
    else (.literal,{ idle with dst := push false })
  | .literal,_ => (.base,{ idle with dst := push false })
  | .base,h =>
    if h.size.isSome then (.base,{ idle with size := pop }) else (.width,idle)
  | .width,h =>
    if h.width.isSome then (.width,{ idle with width := pop }) else (.ready,idle)
  | .call .done,_ => (.ready,idle)
  | .call q,h =>
    let z := Select.rule q h
    (.call z.1,z.2)
  | .ready,_ => (.done,idle)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def embed (s : Local.State Select.PC) : Local.State PC := ⟨.call s.pc,s.data⟩

theorem link (s : Local.State Select.PC) (h : Select.prog.final s.pc = false) :
    Local.step prog (embed s) = embed (Local.step Select.prog s) := by
  obtain ⟨q,d⟩ := s
  cases q <;> first | rfl | exact False.elim (Bool.noConfusion (show true = false from h))

def st (q : PC) (m l : Word) (a c b w : Nat) (v : Word) : Local.State PC :=
  ⟨q,(Select.st .pre m l a c 0 b w [] [] [] [] [] v).data⟩

variable (m l : Word) (a c b w : Nat) (v : Word)

theorem skip (r : Nat) :
    Local.run prog (r+1) (st .skip (putHeader r m) l a c b w v) =
      st .look m ((putHeader r []).reverse ++ l) (a+1) c b w v := by
  induction r generalizing l with
  | zero => rfl
  | succ r ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::l)

theorem pass (rs : List Nat) (h : ∀ r ∈ rs, 2 ≤ r) :
    Local.run prog (Source.headers rs).length
      (st .look (Source.headers rs ++ m) l a (rs.length+c) b w v) =
      st .look m ((Source.headers rs).reverse ++ l) (a+rs.length) c b w v := by
  induction rs generalizing l a with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons r rs ih =>
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (h r (by simp))
    have hr : r = j+2 := by omega
    clear hj
    subst r
    have e : Source.headers ((j+2)::rs) = putHeader (j+2) [] ++ Source.headers rs := rfl
    rw [e,List.length_append,putHeader_length,List.length_nil,Nat.add_zero,
      List.append_assoc,← putHeader_append,List.nil_append,List.length_cons,Nat.succ_add rs.length c,
      Local.add,Local.run,Local.run]
    change Local.run prog _ (Local.run prog (j+1) (st .skip
      (putHeader j (Source.headers rs ++ m)) (true::true::l) a (rs.length+c) b w v)) = _
    rw [skip,ih _ _ (fun d hd => h d (by simp [hd]))]
    simp [putHeader,List.append_assoc,Nat.add_comm,Nat.add_left_comm]

theorem back (ok : Bool) :
    Local.run prog (l.length+1) (st (.back ok) m l a c b w v) =
      st (if ok then .call .pre else .clear) (l.reverse ++ m) [] a c b w v := by
  induction l generalizing m with
  | nil => rfl
  | cons d l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ih (d::m)

theorem clear :
    Local.run prog (a+2) (st .clear m [] a 0 b w v) =
      st .base m [] 0 0 b w (false::false::v) := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem eraseBase :
    Local.run prog (b+1) (st .base m [] 0 0 b w v) = st .width m [] 0 0 0 w v := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih

theorem eraseWidth :
    Local.run prog (w+1) (st .width m [] 0 0 0 w v) = st .ready m [] 0 0 0 0 v := by
  induction w with
  | zero => rfl
  | succ w ih => exact ih

def missTime (rs : List Nat) (base width : Nat) :=
  (Source.headers rs).length + (1 + (((Source.headers rs).length+1) +
    ((rs.length+2) + ((base+1) + (width+1)))))

theorem miss (rs : List Nat) (h : ∀ r ∈ rs, 2 ≤ r) :
    Local.run prog (missTime rs b w)
      (st .look (Source.headers rs ++ m) [] 0 rs.length b w v) =
      st .ready (Source.headers rs ++ m) [] 0 0 0 0 (false::false::v) := by
  have g := pass m [] 0 0 b w v rs h
  simp only [Nat.zero_add,Nat.add_zero,List.append_nil] at g
  rw [missTime,Local.add,g,Local.add prog 1]
  change Local.run prog _ (st (.back false) m (Source.headers rs).reverse rs.length 0 b w v) = _
  rw [Local.add,← List.length_reverse (as := Source.headers rs),back,List.reverse_reverse]
  rw [if_neg (by decide : ¬ false = true),Local.add,clear,Local.add,eraseBase,eraseWidth]

def hitTime (rs : List Nat) :=
  (Source.headers rs).length + (2 + ((Source.headers rs).length+2+1))

theorem hit (rs : List Nat) (h : ∀ r ∈ rs, 2 ≤ r) :
    Local.run prog (hitTime rs)
      (st .look (Source.headers rs ++ true::false::m) [] 0 (rs.length+(c+1)) b w v) =
      st (.call .pre) (Source.headers rs ++ true::false::m) [] rs.length c b w v := by
  have g := pass (true::false::m) [] 0 (c+1) b w v rs h
  simp only [Nat.zero_add,List.append_nil] at g
  rw [hitTime,Local.add,g,Local.add prog 2]
  change Local.run prog _ (st (.back true) m (false::true::(Source.headers rs).reverse)
    rs.length c b w v) = _
  have f := back m (false::true::(Source.headers rs).reverse) rs.length c b w v true
  simp only [List.length_cons,List.length_reverse,List.reverse_cons,List.reverse_reverse,
    List.append_assoc,List.singleton_append] at f
  exact f

end ATL.Encoding.Listed.Forward.Common.Restricted.Seek
