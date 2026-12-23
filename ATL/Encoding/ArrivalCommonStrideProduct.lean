import ATL.Encoding.ArrivalCommonStrideBound

/-! A unary product and offset from a framed factor list. Only the
operand, running product and two temporary stacks are used. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Product
open Stack Op Pipeline.Finite

inductive PC where
  | init | test | factor | copy | back | clear | move | extra | done
  deriving Repr, DecidableEq

noncomputable instance : Cover PC :=
  ⟨[.init,.test,.factor,.copy,.back,.clear,.move,.extra,.done],by intro q; cases q <;> simp⟩

def take := { idle with player := pop }

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .init,_ => (.test,{ idle with menu := push true })
  | .test,h => (if h.player.getD false then .factor else .extra,take)
  | .factor,h => (if h.player.getD false then .copy else .clear,take)
  | .copy,h =>
    if h.menu.isSome then (.copy,{ idle with
      menu := pop, pending := push true, usedPlayer := push true })
    else (.back,idle)
  | .back,h =>
    if h.pending.isSome then (.back,{ idle with pending := pop, menu := push true })
    else (.factor,idle)
  | .clear,h =>
    if h.menu.isSome then (.clear,{ idle with menu := pop }) else (.move,idle)
  | .move,h =>
    if h.usedPlayer.isSome then (.move,{ idle with usedPlayer := pop, menu := push true })
    else (.test,idle)
  | .extra,h =>
    if h.player.getD false then (.extra,{ take with menu := push true }) else (.done,take)
  | .done,_ => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def st (f : Bank Word) (q : PC) (u : Word) (n s m : Nat) : Local.State PC :=
  ⟨q,{ f with player := u, menu := unary n, pending := unary s, usedPlayer := unary m }⟩

variable (f : Bank Word) (u : Word) (n s m : Nat)

theorem copy :
    Local.run prog (n+1) (st f .copy u n s m) = st f .back u 0 (s+n) (m+n) := by
  induction n generalizing s m with
  | zero => rfl
  | succ n ih =>
    rw [show s+n.succ = s+1+n by omega,show m+n.succ = m+1+n by omega]
    exact ih (s+1) (m+1)

theorem back :
    Local.run prog (s+1) (st f .back u n s m) = st f .factor u (n+s) 0 m := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    rw [show n+s.succ = n+1+s by omega]
    exact ih (n+1)

theorem times (r : Nat) :
    Local.run prog (r*(2*n+3)) (st f .factor (putHeader r u) n 0 m) =
      st f .factor (putHeader 0 u) n 0 (m+r*n) := by
  induction r generalizing m with
  | zero => simp [Local.run]
  | succ r ih =>
    rw [Nat.succ_mul,Nat.add_comm,Local.add,show 2*n+3 = (n+1+(n+1))+1 by omega,Local.run]
    change Local.run prog _ (Local.run prog _ (st f .copy (putHeader r u) n 0 m)) = _
    rw [Local.add prog (n+1),copy,Nat.zero_add,back,Nat.zero_add,
      show n+1+(n+1)+1 = 2*n+3 by omega,ih,Nat.succ_mul]
    rw [show m+n+r*n = m+(r*n+n) by omega]

theorem clear :
    Local.run prog (n+1) (st f .clear u n 0 m) = st f .move u 0 0 m := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem move :
    Local.run prog (m+1) (st f .move u n 0 m) = st f .test u (n+m) 0 0 := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [show n+m.succ = n+1+m by omega]
    exact ih (n+1)

def unitCost (n r : Nat) := (r*(2*n+3) + ((n+1)+(r*n+1)+1)) + 1

theorem factor (r : Nat) :
    Local.run prog (unitCost n r) (st f .test (true::putHeader r u) n 0 0) =
      st f .test u (r*n) 0 0 := by
  rw [unitCost,Local.run,Local.add]
  change Local.run prog _ (Local.run prog (r*(2*n+3)) (st f .factor (putHeader r u) n 0 0)) = _
  rw [times,Nat.zero_add,Local.run,Local.add]
  change Local.run prog _ (Local.run prog _ (st f .clear u n 0 (r*n))) = _
  rw [clear,move,Nat.zero_add]

def data : List Nat → Word → Word
  | [],v => false::v
  | r::rs,v => true::putHeader r (data rs v)

def cost : List Nat → Nat → Nat
  | [],_ => 1
  | r::rs,a => unitCost a r + cost rs (r*a)

theorem fold (rs : List Nat) :
    Local.run prog (cost rs n) (st f .test (data rs u) n 0 0) =
      st f .extra u (rs.prod*n) 0 0 := by
  induction rs generalizing n with
  | nil => rw [List.prod_nil,Nat.one_mul]; rfl
  | cons r rs ih =>
    rw [data,cost,Local.add,factor,ih,List.prod_cons,← Nat.mul_assoc,Nat.mul_comm rs.prod]

theorem extra (d : Nat) :
    Local.run prog d (st f .extra (putHeader d u) n 0 0) =
      st f .extra (false::u) (n+d) 0 0 := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [show n+d.succ = n+1+d by omega]
    exact ih (n+1)

def time (rs : List Nat) (d : Nat) := (cost rs 1 + d + 1) + 1

def input (rs : List Nat) (d : Nat) (v : Word) := data rs (putHeader d v)

theorem complete (rs : List Nat) (d : Nat) :
    let x := st f .init (input rs d u) 0 0 0
    Local.run prog (time rs d) x = st f .done u (rs.prod+d) 0 0 ∧
    ∀ t, prog.final (Local.run prog t x).pc = true ↔ time rs d ≤ t := by
  intro x
  apply Local.halt prog (y := st f .extra (false::u) (rs.prod+d) 0 0)
  · rw [Local.run,Local.add]
    change Local.run prog _ (Local.run prog _ (st f .test (data rs (putHeader d u)) 1 0 0)) = _
    rw [fold,Nat.mul_one,extra]
  · rfl
  · rfl
  · rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Product
