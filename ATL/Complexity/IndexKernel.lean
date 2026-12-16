import ATL.Complexity.WordPath

/-! Fixed-control program for one direction. The caller supplies
edge endpoints in two arrays at addresses 1 through E in reverse
list order. One tick performs one access, test or counter update. -/
namespace ATL.Complexity.IndexKernel
open IndexMemory WordPath

structure Input where
  keys : Bank
  values : Bank

inductive PC where
  | reset (i : Nat)
  | zeroHead (i : Nat)
  | zeroDegree (i : Nat)
  | test (j : Nat)
  | advance (j : Nat)
  | key (j : Nat)
  | value (j u : Nat)
  | oldHead (j u v : Nat)
  | saveLink (j u v h : Nat)
  | saveItem (j u v : Nat)
  | setHead (j u : Nat)
  | degree (j u : Nat)
  | increase (j u d : Nat)
  | setDegree (j u d : Nat)
  | done

structure State where
  pc : PC
  rows : Rows

variable (a : Input) (E : Nat)
def tick (s : State) : State :=
  let r := s.rows
  match s.pc with
  | .reset 0 => ⟨.test 0,r⟩
  | .reset (i+1) => ⟨.zeroHead i,r⟩
  | .zeroHead i => ⟨.zeroDegree i,{r with head := put r.head i 0}⟩
  | .zeroDegree i => ⟨.reset i,{r with degree := put r.degree i 0}⟩
  | .test j => ⟨if j = E then .done else .advance j,r⟩
  | .advance j => ⟨.key (j+1),r⟩
  | .key j => ⟨.value j (a.keys j),r⟩
  | .value j u => ⟨.oldHead j u (a.values j),r⟩
  | .oldHead j u v => ⟨.saveLink j u v (r.head u),r⟩
  | .saveLink j u v h => ⟨.saveItem j u v,{r with link := put r.link j h}⟩
  | .saveItem j u v => ⟨.setHead j u,{r with item := put r.item j v}⟩
  | .setHead j u => ⟨.degree j u,{r with head := put r.head u j}⟩
  | .degree j u => ⟨.increase j u (r.degree u),r⟩
  | .increase j u d => ⟨.setDegree j u (d+1),r⟩
  | .setDegree j u d => ⟨.test j,{r with degree := put r.degree u d}⟩
  | .done => s

def legal (B : Nat) (s : State) : Prop :=
  match s.pc with
  | .reset i | .zeroHead i | .zeroDegree i => i ≤ B
  | .test j => j ≤ B ∧ E ≤ B
  | .advance j => j+1 ≤ B
  | .key j => j ≤ B ∧ a.keys j ≤ B
  | .value j _ => j ≤ B ∧ a.values j ≤ B
  | .oldHead _ u _ => u ≤ B ∧ s.rows.head u ≤ B
  | .saveLink j _ _ h => j ≤ B ∧ h ≤ B
  | .saveItem j _ v => j ≤ B ∧ v ≤ B
  | .setHead j u => u ≤ B ∧ j ≤ B
  | .degree _ u => u ≤ B ∧ s.rows.degree u ≤ B
  | .increase _ _ d => d+1 ≤ B
  | .setDegree _ u d => u ≤ B ∧ d ≤ B
  | .done => True

def machine : Machine State :=
  ⟨tick a E,legal a E,fun s => match s.pc with | .done => true | _ => false⟩

end ATL.Complexity.IndexKernel
