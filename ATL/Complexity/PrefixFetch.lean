import ATL.Complexity.PrefixUntil

/-! A terminal test precedes both subtractions and both loads.
No word beyond the prefix is consulted on termination. -/
namespace ATL.Complexity.PrefixFetch
open WordPath WordISA PrefixImage

inductive PC where
  | test | last | address | tagWord | dataWord | ready | done

def code : PC → Ins PC
  | .test => .lt .row .n .last .done
  | .last => .calc .i .sub .n .one .address
  | .address => .calc .i .sub (.reg .i) .row .tagWord
  | .tagWord => .load .src .key (.reg .i) .dataWord
  | .dataWord => .load .dst .value (.reg .i) .ready
  | .ready | .done => .stop

variable (b : Image) (i : Nat) {B : Nat}
def cpu := WordISA.machine ⟨b.size,0,0,0,i⟩ code
def start : State PC := ⟨.test,zero,PrefixStore.memory b.tags b.data⟩
def finish : State PC :=
  let j := addr b.size i
  ⟨.ready,{zero with i := j,src := b.tags j,dst := b.data j},(start b).m⟩

theorem terminal (e : i = b.size) (l : b.size ≤ B) :
    Path (cpu b i) B (start b) 1 ⟨.done,zero,(start b).m⟩ := by
  subst i
  refine .step rfl ⟨l,l⟩ ?_
  change Path (cpu b b.size) B ⟨if b.size < b.size then .last else .done,_,_⟩ _ _
  rw [if_neg (Nat.lt_irrefl _)]
  exact .refl _

theorem live {k p : Nat} {o : Encoding.Instructions.Op k p}
    (h : i < b.size) (l : b.size ≤ B) (a : p ≤ B) (t : 5 ≤ B)
    (e : Cell b (addr b.size i) o) :
    Path (cpu b i) B (start b) 5 (finish b i) := by
  have sm := (address h).1
  have j := Nat.le_trans (Nat.le_of_lt sm) l
  obtain ⟨x,y⟩ := PrefixStore.limits o _ (Nat.lt_of_lt_of_le sm l) a t
  rw [← e.1] at x
  rw [← e.2.1] at y
  have r : i ≤ B := by omega
  have z : b.size-1 ≤ B := by omega
  refine .step rfl ⟨r,l⟩ ?_
  change Path (cpu b i) B ⟨if i < b.size then .last else .done,_,_⟩ _ _
  rw [if_pos h]
  exact .step rfl ⟨l,show 1 ≤ B by omega,z⟩ (.step rfl ⟨z,r,j⟩
    (.step rfl ⟨j,x⟩ (.step rfl ⟨j,y⟩ (.refl _))))

end ATL.Complexity.PrefixFetch
