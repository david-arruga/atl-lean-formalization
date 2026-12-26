import ATL.Encoding.ListedLength

/-! MC-011. The oracle answers a single predecessor question on
the fixed listed system. The caller supplies both materialized
masks and the state. Validity is a separate promise. The oracle
does not receive code that recomputes a child formula on demand. -/
namespace ATL.Complexity.ATSOracle
open Encoding

abbrev Source := Listed.Source
abbrev Region (x : Source) := Vector Bool x.states.val
abbrev Team (x : Source) := Vector Bool x.players.val
abbrev Location (x : Source) := Fin x.states.val
abbrev Ask (x : Source) := Team x → Region x → Location x → Bool

def Exact (x : Source) (ok : x.Valid) (ask : Ask x) :=
  ∀ c t s, ask c t s = true ↔
    (x.system ok).toModel.cpre (InputFormula.members c) (InputFormula.members t) s

structure Report (x : Source) where
  out : Region x
  calls : Nat
  work : Nat

def copy {n : Nat} (v : Vector Bool n) : Vector Bool n :=
  Vector.ofFn fun i => v[i.val]

theorem copy_eq {n : Nat} (v : Vector Bool n) : copy v = v := by
  apply Vector.ext
  intro i hi
  simp [copy]

variable (x : Source) (ask : Ask x)

/-- One row request per state. Both masks are copied for each
request. The source is shared. The state is an indexed address. -/
def batch (c : Team x) (t : Region x) : Region x :=
  Vector.ofFn fun s => ask (copy c) (copy t) s

/-- Gate applied after the batch. For Release the target must
still hold at an exit state. -/
inductive Gate (x : Source) where
  | step
  | keep (p : Region x)
  | reach (p t : Region x)
  | release (p t : Region x)

def combine (g : Gate x) (a : Region x) : Region x :=
  Vector.ofFn fun s => match g with
    | .step => a[s.val]
    | .keep p => p[s.val] && a[s.val]
    | .reach p t => t[s.val] || (p[s.val] && a[s.val])
    | .release p t => t[s.val] && (p[s.val] || a[s.val])

/-- Indexed tariff. Allocate each vector, visit all components
and read or store one bit at a time. Per state the two mask copies
have four units per bit. A further twenty-four cover vector and
address preparation, one answer, gate dispatch, at most three
indexed reads, Boolean operations and storage. Eight cover loop
and outer vector setup. Internal oracle work is excluded. -/
def roundWork :=
  x.states.val * (4*(x.players.val+x.states.val)+24)+8

def rounds (c : Team x) (g : Gate x) (seed : Region x) : Nat → Report x
  | 0 => ⟨seed,0,1⟩
  | n+1 =>
    let r := rounds c g seed n
    let a := batch x ask c r.out
    ⟨combine x g a,r.calls+x.states.val,r.work+roundWork x⟩

theorem rounds_calls (c : Team x) (g : Gate x) (seed : Region x) (n : Nat) :
    (rounds x ask c g seed n).calls = n * x.states.val := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => simp only [rounds,ih,Nat.succ_mul]

theorem rounds_work (c : Team x) (g : Gate x) (seed : Region x) (n : Nat) :
    (rounds x ask c g seed n).work = 1+n * roundWork x := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => simp only [rounds,ih,Nat.succ_mul,Nat.add_assoc]

end ATL.Complexity.ATSOracle
