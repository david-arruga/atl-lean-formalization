import ATL.Complexity.MaskWords

/-! Two scalar stores per occurrence. A strategic instruction names
its own reserved row. Repeated subtrees may therefore use distinct rows. -/
namespace ATL.Complexity.PrefixStore
open Encoding PrefixImage IndexMemory
open Instructions (Op)
variable {k p B : Nat}
open WordPath
open WordISA (Ins Mem State zero)

inductive PC where
  | tagWord | dataWord | advance | done

def code : PC → Ins PC
  | .tagWord => .save .key .row .n .dataWord
  | .dataWord => .save .value .row .e .advance
  | .advance => .calc .i .add .row .one .done
  | .done => .stop

variable (b : Image) (o : Op k p)

def cpu := WordISA.machine ⟨tag o,payload b.size o,0,0,b.size⟩ code

def memory (a v : Bank) : Mem :=
  ⟨⟨a,v⟩,WordRegion.blank,WordRegion.zero,WordRegion.zero,WordRegion.zero⟩

def start : State PC := ⟨.tagWord,zero,memory b.tags b.data⟩
def finish : State PC := ⟨.done,{zero with i := b.size+1},
  memory (put b.tags b.size (tag o)) (put b.data b.size (payload b.size o))⟩

theorem limits (n : Nat) (l : n < B) (a : p ≤ B) (t : 5 ≤ B) :
    tag o ≤ B ∧ payload n o ≤ B := by
  cases o <;> simp only [tag,payload] <;> omega

theorem path (l : b.size < B) (a : p ≤ B) (t : 5 ≤ B) :
    Path (cpu b o) B (start b) 3 (finish b o) := by
  obtain ⟨x,y⟩ := limits o b.size l a t
  have i := Nat.le_of_lt l
  exact .step rfl ⟨i,x⟩ (.step rfl ⟨i,y⟩
    (.step rfl ⟨i,show 1 ≤ B by omega,l⟩ (.refl _)))

def record (z : State PC) (ms : Nat → Bank) : Image :=
  ⟨z.f.i,z.m.input.keys,z.m.input.values,ms⟩

def install (b : Image) (v : Bank) : Image :=
  {b with masks := fun j => if j = b.size-1 then v else b.masks j}

def push : Image :=
  let r := record (finish b o) b.masks
  match mask o with
  | none => r
  | some c => install r (MaskWords.overlay c (b.masks b.size) k)

theorem size : (push b o).size = b.size+1 := by
  unfold push
  cases mask o <;> rfl

end ATL.Complexity.PrefixStore
