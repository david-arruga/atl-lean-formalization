import ATL.Complexity.PrefixImage

/-! Copy one explicit mask into a reserved row without clearing
the tail. Each iteration has one source load and one destination store. -/
namespace ATL.Complexity.MaskWords
open WordISA WordPath IndexMemory
variable {k B : Nat} (c : Vector Bool k) (old : Bank)

inductive PC where
  | test | read | write | advance | done

def code : PC → Ins PC
  | .test => .lt (.reg .i) .n .read .done
  | .read => .load .u .link (.reg .i) .write
  | .write => .save .tmp (.reg .i) (.reg .u) .advance
  | .advance => .calc .i .add (.reg .i) .one .test
  | .done => .stop

def cpu (k : Nat) := WordISA.machine ⟨k,0,0,0,0⟩ code

def source : Bank := fun j => if h : j < k then c[j].toNat else 0
def overlay (n : Nat) : Bank := fun j => if j < n then source c j else old j
def memory (v : Bank) : Mem :=
  ⟨⟨WordRegion.zero,WordRegion.zero⟩,{WordRegion.blank with link := source c},
    WordRegion.zero,WordRegion.zero,v⟩

def start : State PC := ⟨.test,zero,memory c old⟩

theorem path (kb : k ≤ B) (n : Nat) (l : n ≤ k) :
    ∃ u, Path (cpu k) B (start c old) (4*n)
      ⟨.test,{zero with i := n,u := u},memory c (overlay c old n)⟩ := by
  induction n with
  | zero =>
    simp [start]
    exact ⟨0,.refl _⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih (by omega)
    have e : overlay c old (n+1) = put (overlay c old n) n (source c n) := by
      funext j
      by_cases a : j = n
      · subst j; simp [overlay,put]
      · simp [overlay,put,a,show j < n+1 ↔ j < n by omega]
    have b : source c n ≤ B := by
      rw [source,dif_pos (show n < k by omega)]
      cases c[n] <;> simp <;> omega
    have i : n ≤ B := by omega
    rw [Nat.mul_succ,e]
    refine ⟨source c n,join h (.step rfl ⟨i,kb⟩ ?_)⟩
    change Path (cpu k) B ⟨if n < k then .read else .done,_,_⟩ _ _
    rw [if_pos (show n < k from l)]
    exact .step rfl ⟨i,b⟩ (.step rfl ⟨i,b⟩
      (.step rfl ⟨i,show 1 ≤ B by omega,show n+1 ≤ B by omega⟩ (.refl _)))

theorem full (kb : k ≤ B) :
    ∃ u, Path (cpu k) B (start c old) (4*k+1)
      ⟨.done,{zero with i := k,u := u},memory c (overlay c old k)⟩ := by
  obtain ⟨u,h⟩ := path c old kb k (Nat.le_refl _)
  refine ⟨u,join h (.step rfl ⟨kb,kb⟩ ?_)⟩
  change Path (cpu k) B ⟨if k < k then .read else .done,_,_⟩ _ _
  rw [if_neg (Nat.lt_irrefl _)]
  exact .refl _

def copy := (execute (cpu k) (4*k+1) (start c old)).m.tmp

theorem correct : copy c old = overlay c old k := by
  obtain ⟨_,h⟩ := full c old (Nat.le_refl _)
  rw [copy,stops h rfl (Nat.le_refl _)]
  rfl

end ATL.Complexity.MaskWords
