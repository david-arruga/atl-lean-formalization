import ATL.Encoding.ArrivalCommonRadixRequest

/-! A loop over action indices for one inline menu. A single reusable
configuration holds player counts, base and width. Its source contains
no radix lists. The count tape supplies the number of calls. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Repeat
open Stack Op Pipeline.Finite

inductive PC where
  | test | rank | pre | post | base | width | call (q : Select.PC)
  | rewind | reset | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.test,.rank,.pre,.post,.base,.width,.rewind,.reset,.done] ++ Cover.all.map PC.call,by
    intro q
    cases q with
    | call j => exact List.mem_append_right _ (unary_mem PC.call j)
    | _ => simp⟩

def take (b : Bool) := { idle with pending := pop, usedPlayer := push b }

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .test,h =>
    if h.bits.isSome then (.rank,{ idle with bits := pop }) else (.done,idle)
  | .rank,h =>
    if h.bits.isSome then (.rank,{ idle with
      bits := pop, action := push true, usedAction := push true })
    else (.pre,idle)
  | .pre,h =>
    if h.pending.getD false then (.pre,{ take true with player := push true })
    else (.post,take false)
  | .post,h =>
    if h.pending.getD false then (.post,{ take true with right := push true })
    else (.base,take false)
  | .base,h =>
    if h.pending.getD false then (.base,{ take true with size := push true })
    else (.width,take false)
  | .width,h =>
    if h.pending.getD false then (.width,{ take true with width := push true })
    else (.call .pre,take false)
  | .call .done,_ => (.rewind,idle)
  | .call q,h =>
    let z := Select.rule q h
    (.call z.1,{z.2 with usedPlayer := keep, usedAction := keep})
  | .rewind,h =>
    match h.usedPlayer with
    | some b => (.rewind,{ idle with usedPlayer := pop, pending := push b })
    | none => (.reset,idle)
  | .reset,h =>
    if h.usedAction.isSome then (.reset,{ idle with usedAction := pop, bits := push true })
    else (.test,idle)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def embed (f : Word) (i : Nat) (s : Local.State Select.PC) : Local.State PC :=
  ⟨.call s.pc,{s.data with usedPlayer := f, usedAction := unary i}⟩

set_option maxHeartbeats 1500000 in
theorem link (f : Word) (i : Nat) (s : Local.State Select.PC)
    (h : Select.prog.final s.pc = false) :
    Local.step prog (embed f i s) = embed f i (Local.step Select.prog s) := by
  obtain ⟨q,d⟩ := s
  cases q with
  | send j => cases j <;> rfl
  | tag j => cases j <;> rfl
  | done => exact False.elim (Bool.noConfusion (show true = false from h))
  | _ => rfl

def st (q : PC) (m v f g : Word) (t i j a c b w : Nat) : Local.State PC :=
  ⟨q,{ (Select.st .pre m [] a c i b w f (unary t) [] [] [] v).data with
    usedPlayer := g, usedAction := unary j }⟩

def config (a c b w : Nat) := putHeader a (putHeader c (putHeader b (putHeader w [])))

variable (m v f g : Word) (t i j a c b w : Nat)

theorem rank :
    Local.run prog (t+1) (st .rank m v f g t i j a c b w) =
      st .pre m v f g 0 (i+t) (j+t) a c b w := by
  induction t generalizing i j with
  | zero => rfl
  | succ t ih =>
    rw [show i+t.succ = i+1+t by omega,show j+t.succ = j+1+t by omega]
    exact ih (i+1) (j+1)

theorem pre (r : Nat) :
    Local.run prog (r+1) (st .pre m v (putHeader r f) g t i j a c b w) =
      st .post m v f ((putHeader r []).reverse ++ g) t i j (a+r) c b w := by
  induction r generalizing g a with
  | zero => rfl
  | succ r ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show a+r.succ = a+1+r by omega]
    exact ih (true::g) (a+1)

theorem post (r : Nat) :
    Local.run prog (r+1) (st .post m v (putHeader r f) g t i j a c b w) =
      st .base m v f ((putHeader r []).reverse ++ g) t i j a (c+r) b w := by
  induction r generalizing g c with
  | zero => rfl
  | succ r ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show c+r.succ = c+1+r by omega]
    exact ih (true::g) (c+1)

theorem base (r : Nat) :
    Local.run prog (r+1) (st .base m v (putHeader r f) g t i j a c b w) =
      st .width m v f ((putHeader r []).reverse ++ g) t i j a c (b+r) w := by
  induction r generalizing g b with
  | zero => rfl
  | succ r ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show b+r.succ = b+1+r by omega]
    exact ih (true::g) (b+1)

theorem width (r : Nat) :
    Local.run prog (r+1) (st .width m v (putHeader r f) g t i j a c b w) =
      st (.call .pre) m v f ((putHeader r []).reverse ++ g) t i j a c b (w+r) := by
  induction r generalizing g w with
  | zero => rfl
  | succ r ih =>
    simp only [putHeader,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show w+r.succ = w+1+r by omega]
    exact ih (true::g) (w+1)

theorem rewind :
    Local.run prog (g.length+1) (st .rewind m v f g t i j a c b w) =
      st .reset m v (g.reverse ++ f) [] t i j a c b w := by
  induction g generalizing f with
  | nil => rfl
  | cons d g ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ih (d::f)

theorem reset :
    Local.run prog (j+1) (st .reset m v f [] t 0 j 0 0 0 0) =
      st .test m v f [] (t+j) 0 0 0 0 0 0 := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [show t+j.succ = t+1+j by omega]
    exact ih (t+1)

end ATL.Encoding.Listed.Forward.Common.Restricted.Repeat
