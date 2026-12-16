import ATL.Complexity.LabelTraffic

/-! Flatten a single row. The output address is carried across
rows, so neither division nor a hidden table conversion is required. -/
namespace ATL.Complexity.LabelPackRow
open WordISA WordPath IndexMemory
variable {q p : Nat} (v : Vector (Vector Bool p) q) (old : Bank)

inductive PC where
  | test | read | store | advance | inc | done

def code : PC → Ins PC
  | .test => .lt (.reg .i) .n .read .done
  | .read => .load .u .link (.reg .i) .store
  | .store => .save .tmp (.reg .h) (.reg .u) .advance
  | .advance => .calc .h .add (.reg .h) .one .inc
  | .inc => .calc .i .add (.reg .i) .one .test
  | .done => .stop

def cpu (p : Nat) := WordISA.machine ⟨p,0,0,0,0⟩ code

def written (n : Nat) : Bank := fun j =>
  if j < n then LabelBank.view v old j else old j

def start (i : Fin q) (j : Nat) (b : Bank) : State PC :=
  ⟨.test,{zero with h := j},MaskWords.memory v[i.val] b⟩

def atTest (i : Fin q) (a u : Nat) : State PC :=
  let j := i.val*p+a
  ⟨.test,{zero with h := j,i := a,u := u},MaskWords.memory v[i.val] (written v old j)⟩

theorem update (i : Fin q) (a : Fin p) :
    written v old (i.val*p+a.val+1) =
      put (written v old (i.val*p+a.val)) (i.val*p+a.val) (MaskWords.source v[i.val] a.val) := by
  funext j
  by_cases e : j = i.val*p+a.val
  · subst j
    have h := LabelBank.viewed v old i a
    unfold LabelBank.addr at h
    simp [written,put,h,MaskWords.source,a.isLt]
  · simp [written,put,e,show j < i.val*p+a.val+1 ↔ j < i.val*p+a.val by omega]

def limit (q p : Nat) := q*p+q+p+1

theorem loop (i : Fin q) (a : Nat) (l : a ≤ p) :
    ∃ u, Path (cpu p) (limit q p) (start v i (i.val*p) (written v old (i.val*p)))
      (5*a) (atTest v old i a u) := by
  induction a with
  | zero => exact ⟨0,.refl _⟩
  | succ a ih =>
    obtain ⟨u,h⟩ := ih (by omega)
    let j : Fin p := ⟨a,l⟩
    have sm : i.val*p+a < q*p := LabelBank.range i j
    have x : a ≤ limit q p := by unfold limit; omega
    have y : i.val*p+a ≤ limit q p := by unfold limit; omega
    have o : 1 ≤ limit q p := by unfold limit; omega
    have b : MaskWords.source v[i.val] a ≤ limit q p := by
      simp only [MaskWords.source,dif_pos (show a < p from l)]
      exact NextOperand.bit _ o
    rw [Nat.mul_succ]
    refine ⟨MaskWords.source v[i.val] a,join h (.step rfl ⟨x,show p ≤ limit q p by unfold limit; omega⟩ ?_)⟩
    change Path (cpu p) _ ⟨if a < p then .read else .done,_,_⟩ _ _
    rw [if_pos (show a < p from l)]
    have e := update v old i j
    dsimp only [atTest]
    rw [← Nat.add_assoc,e]
    exact .step rfl ⟨x,b⟩ (.step rfl ⟨y,b⟩ (.step rfl
      ⟨y,o,show i.val*p+a+1 ≤ limit q p by unfold limit; omega⟩
      (.step rfl ⟨x,o,show a+1 ≤ limit q p by unfold limit; omega⟩ (.refl _))))

end ATL.Complexity.LabelPackRow
