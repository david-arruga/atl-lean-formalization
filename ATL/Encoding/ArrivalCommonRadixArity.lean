import ATL.Encoding.ArrivalCommonRadixActions

/-! A menu measurement subroutine. Borrow the first unary field of
the loop configuration, restore it, and count the chosen header.
Both inputs are preserved even at the last player. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Arity
open Stack Op Pipeline.Finite

inductive PC where
  | seek | skip | read | back | restore | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.seek,.skip,.read,.back,.restore,.done],by intro q; cases q <;> simp⟩

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .seek,h =>
    if h.pending.getD false then (.skip,{ idle with pending := pop, player := push true })
    else (.read,idle)
  | .skip,h =>
    let b := h.menu.getD false
    (if b then .skip else .seek,Select.readOp b)
  | .read,h =>
    if h.menu.getD false then (.read,{ Select.readOp true with bits := push true })
    else (.back,Select.readOp false)
  | .back,h =>
    match h.left with
    | some b => (.back,{ idle with left := pop, menu := push b })
    | none => (.restore,idle)
  | .restore,h =>
    if h.player.isSome then (.restore,{ idle with player := pop, pending := push true })
    else (.done,idle)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩
def st (q : PC) (m l f v : Word) (a t : Nat) : Local.State PC :=
  ⟨q,{ (Repeat.waiting m f v t).data with left := l, player := unary a }⟩

variable (m l f v : Word) (a t : Nat)

theorem skip (r : Nat) :
    Local.run prog (r+1) (st .skip (putHeader r m) l f v a t) =
      st .seek m ((putHeader r []).reverse ++ l) f v a t := by
  induction r generalizing l with
  | zero => rfl
  | succ r ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::l)

theorem seek (rs : List Nat) :
    Local.run prog (Select.cost rs) (st .seek (Source.headers rs ++ m) l
      (putHeader rs.length f) v a t) =
      st .seek m ((Source.headers rs).reverse ++ l) (false::f) v (a+rs.length) t := by
  induction rs generalizing l a with
  | nil => rfl
  | cons r rs ih =>
    rw [Select.headers_cons,Select.cost,Local.add,List.length_cons,Local.run]
    change Local.run prog _ (Local.run prog (r+1) (st .skip
      (putHeader r (Source.headers rs ++ m)) l (putHeader rs.length f) v (a+1) t)) = _
    rw [skip,ih]
    simp [Source.headers,List.append_assoc,Nat.add_comm,Nat.add_left_comm]

theorem read (r : Nat) :
    Local.run prog (r+1) (st .read (putHeader r m) l f v a t) =
      st .back m ((putHeader r []).reverse ++ l) f v a (t+r) := by
  induction r generalizing l t with
  | zero => rfl
  | succ r ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show t+r.succ = t+1+r by omega]
    exact ih (true::l) (t+1)

theorem back :
    Local.run prog (l.length+1) (st .back m l f v a t) =
      st .restore (l.reverse ++ m) [] f v a t := by
  induction l generalizing m with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ih (b::m)

theorem restore :
    Local.run prog a (st .restore m [] (false::f) v a t) =
      st .restore m [] (putHeader a f) v 0 t := by
  have aux (i : Nat) :
      Local.run prog a (st .restore m [] (putHeader i f) v a t) =
        st .restore m [] (putHeader (i+a) f) v 0 t := by
    induction a generalizing i with
    | zero => rfl
    | succ a ih =>
      rw [show i+a.succ = i+1+a by omega]
      exact ih (i+1)
  have h := aux 0
  rw [Nat.zero_add] at h
  exact h

def ticks (rs : List Nat) (r : Nat) :=
  Select.cost rs + (1 + ((r+1) +
    (((putHeader r []).reverse ++ (Source.headers rs).reverse).length+1 + rs.length))) + 1

def boot (m f v : Word) := st .seek m [] f v 0 0
def result (m f v : Word) (r : Nat) := st .done m [] f v 0 r

theorem measure (rs : List Nat) (r : Nat) :
    let z := Source.headers rs ++ putHeader r m
    let g := putHeader rs.length f
    Local.run prog (ticks rs r) (boot z g v) = result z g v r ∧
    ∀ j, prog.final (Local.run prog j (boot z g v)).pc = true ↔ ticks rs r ≤ j := by
  intro z g
  apply Local.halt prog (y := st .restore z [] g v 0 r)
  · unfold boot z g
    rw [Local.add,seek,List.append_nil,Nat.zero_add,Local.add prog 1]
    change Local.run prog _ (st .read (putHeader r m) (Source.headers rs).reverse
      (false::f) v rs.length 0) = _
    rw [Local.add,read,Nat.zero_add,Local.add,back,restore]
    simp [List.append_assoc,← putHeader_append]
  · rfl
  · rfl
  · rfl

variable {k : Nat} (d : Menus k) (p : Fin k) (b n : Nat)
def time := ticks ((Setup.radices d).take p.val) (d p).val

theorem complete (u : Word) :
    let s := Source.headers (Setup.radices d) ++ u
    let cfg := Repeat.setup p b n
    Local.run prog (time d p) (boot s cfg v) = result s cfg v (d p).val ∧
    ∀ j, prog.final (Local.run prog j (boot s cfg v)).pc = true ↔ time d p ≤ j := by
  let l := (Setup.radices d).take p.val
  let tail := (Setup.radices d).drop (p.val+1)
  have e : Source.headers (Setup.radices d) ++ u =
      Source.headers l ++ putHeader (d p).val (Source.headers tail ++ u) := by
    have e' : Setup.radices d = l ++ (d p).val :: tail := Source.cut d p
    rw [e']
    simp [Source.headers,List.append_assoc,← putHeader_append]
  have h := measure (Source.headers tail ++ u) (putHeader (k-(p.val+1))
    (putHeader b (putHeader (indexWidth n) []))) v l (d p).val
  have len : l.length = p.val := by
    simp [l,Select.count,Nat.min_eq_left (Nat.le_of_lt p.isLt)]
  dsimp only at h
  rw [← e,len] at h
  exact h

end ATL.Encoding.Listed.Forward.Common.Restricted.Arity
