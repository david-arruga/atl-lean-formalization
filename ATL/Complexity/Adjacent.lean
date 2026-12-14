import ATL.Complexity.ScratchLoop

/-! Adjacent zero registers of the same width, with a fixed register count. -/
namespace ATL.Complexity.Adjacent
open Transducer BinaryCounter ScratchBlock ScratchLoop LengthRegister LengthNavigation

abbrev extend := install.chain (loop 1)

variable {w : List Bool}

def cell {n : Nat} (i : Position w) (q : Fin n) (p : Nat) (t : Tape) :
    Internal n 1 w := ⟨q,i,p,t⟩

/-- Only the source register and the newly allocated interval are visited.
The source need not encode zero. -/
theorem append (i : Position w) (p : Nat) (t : Tape) (bs : List Bool)
    (free : ∀ j ≥ p+bs.length+2, t j = .blank) :
    Silent extend p (p+bs.length+2+bs.length+1)
      (cell i extend.start p (layout p bs t))
      (cell i (rightLabel 3 (stop 1)) (p+bs.length+2) (pair p t bs bs.length)) := by
  have a := (prepareAt i p t bs free).transfer (chain_left install (loop 1)) (by
    intro e
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Internal.control e))
  have b := allocationAt 1 i p t bs free 0
  rw [Nat.one_mul,Nat.zero_add] at b
  have z := b.transfer (chain_right install (loop 1)) (by
    intro e
    have eq := congrArg (fun x => x.control.val) e
    change 0 = 7 at eq
    contradiction)
  exact (a.widen (Nat.le_refl _) (by omega)).trans z

theorem preserve_source (p : Nat) (t : Tape) (bs : List Bool) (j : Nat)
    (h : j < p+bs.length+2) :
    pair p t bs bs.length j = layout p bs t j :=
  before_pair p t bs _ _ h

/-- Register zero follows the length delimiter. Each successor skips
the previous marker, digits and delimiter. -/
def widthAt (c : Nat) (w : List Bool) := c*((bits w.length).length+1)

def offset (c r : Nat) (w : List Bool) := boundary w + r*(widthAt c w+2)

def bank (c : Nat) (w : List Bool) : Nat → Tape
  | 0 => source (bits w.length)
  | r+1 => layout (offset c r w) (List.replicate (widthAt c w) false) (bank c w r)

theorem stride (c r : Nat) (w : List Bool) :
    offset c (r+1) w = offset c r w + widthAt c w + 2 := by
  unfold offset
  rw [Nat.succ_mul]
  omega

theorem fresh (c r : Nat) (w : List Bool) (j : Nat) (h : offset c r w ≤ j) :
    bank c w r j = .blank := by
  induction r with
  | zero =>
    simp only [offset,Nat.zero_mul,Nat.add_zero,boundary] at h
    exact tail_blank _ _ h
  | succ r ih =>
    rw [stride] at h
    rw [bank,frame _ _ _ _ (.inr (by rw [List.length_replicate]; omega))]
    exact ih (by omega)

theorem earlier (c r : Nat) (w : List Bool) (j : Nat) (h : j < offset c r w) :
    bank c w (r+1) j = bank c w r j := by
  rw [bank,frame _ _ _ _ (.inl h)]

/-- The last marker is the entry point for the next extension. -/
def Ready {n : Nat} (M : Transducer n 1) (c r : Nat) : Prop :=
  ∀ w : List Bool, ∃ t, M.FirstHalt w t ∧
    (M.run w t).input = cursor w w.length (Nat.le_refl _) ∧
    (M.run w t).head = offset c r w ∧ (M.run w t).tape = bank c w (r+1) ∧
    M.output w t = [] ∧ M.space w t ≤ offset c (r+1) w

theorem initial_bank (c : Nat) : Ready (allocator c) c 0 := by
  intro w
  obtain ⟨t,h,e,o,b⟩ := run_allocator c w
  refine ⟨t,h,?_,?_,?_,o,?_⟩
  · rw [e]; rfl
  · rw [e]; simp [finalConfig,relabel,pt,offset]
  · rw [e,bank]
    simp [finalConfig,relabel,pt,area,offset,widthAt,bank,boundary]
  · simp only [offset,widthAt,boundary]
    omega


theorem Ready.next {n c r : Nat} {M : Transducer n 1} (h : Ready M c r) :
    Ready (M.chain extend) c (r+1) := by
  intro w
  obtain ⟨s,hs,ei,ej,et,out,bound⟩ := h w
  obtain ⟨eq,oe,sz⟩ := Simulates.prefix (chain_left M extend) rfl hs s (Nat.le_refl _)
  have entry : (M.chain extend).run w s =
      relabel (rightLabel n) (cell (cursor w w.length (Nat.le_refl _)) extend.start
        (offset c r w) (bank c w (r+1))) := by
    rw [eq]
    have stopM := hs.1
    unfold Halted at stopM
    unfold relabel leftLabel
    rw [if_pos stopM,ei,ej,et]
    rfl
  have a := append (cursor w w.length (Nat.le_refl _)) (offset c r w) (bank c w r)
    (List.replicate (widthAt c w) false) (fun j hj => fresh _ _ _ _ (by omega))
  rw [List.length_replicate,← stride] at a
  have z := a.transfer (chain_right M extend) (by
    intro e
    have eq := congrArg (fun x => x.control.val) e
    change 0 = 10 at eq
    contradiction)
  obtain ⟨u,_,last,o,b⟩ := z.realize (t := s) entry
  have halt : (M.chain extend).Halted w u := by
    unfold Halted
    rw [last]
    simp [relabel,cell,chain,rightLabel,extend]
    rfl
  obtain ⟨t,le,ht⟩ := earliest u halt
  obtain ⟨fr,fo⟩ := (M.chain extend).frozen ht.1 le
  refine ⟨t,ht,?_,?_,?_,fo.symm.trans (o.trans (oe.trans out)),?_⟩
  · rw [← fr,last]; rfl
  · rw [← fr,last]; rfl
  · rw [← fr,last,bank,stride]
    simp only [cell,relabel,pair,List.length_replicate,bank]
  · have := (M.chain extend).space_mono (w := w) le
    rw [stride c (r+1)]
    omega

def states (c : Nat) : Nat → Nat
  | 0 => (13+(3+(c+4)))+size c
  | r+1 => states c r + (3+size 1)

/-- The control size depends only on c and the number of extra registers. -/
def build (c : Nat) : (r : Nat) → Transducer (states c r) 1
  | 0 => allocator c
  | r+1 => (build c r).chain extend

theorem ready_bank (c r : Nat) : Ready (build c r) c r := by
  induction r with
  | zero => exact initial_bank c
  | succ r ih => exact ih.next


/-- Later allocations preserve every cell before their first marker. -/
theorem stable (c r s : Nat) (w : List Bool) (j : Nat)
    (h : j < offset c r w) (le : r ≤ s) : bank c w s j = bank c w r j := by
  induction le with
  | refl => rfl
  | @step s le ih =>
    have mono : offset c r w ≤ offset c s w :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
    rw [earlier _ _ _ _ (by omega),ih]

/-- Every allocated register can represent the stream ceiling. The
number r of extra registers is fixed before the input is supplied. -/
theorem stream_bank (n a k r : Nat) :
    ∃ c : Nat, Ready (build c r) c r ∧ ∀ w : List Bool,
      ClaimGame.Stream.ceiling n a (ClaimGame.Stream.deadline k w.length) <
        2^(widthAt c w) ∧
      offset c (r+1) w ≤ (4+(r+1)*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,h⟩ := ClaimGame.Stream.measured_capacity n a k
  refine ⟨c,ready_bank _ _,fun w => ?_⟩
  obtain ⟨cap,sz⟩ := h w.length
  have pos : 1 ≤ (w.length+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
    omega
  have hh := width_bound w.length
  refine ⟨cap,?_⟩
  unfold offset boundary widthAt
  rw [Nat.add_mul 4,Nat.mul_assoc (r+1),Nat.add_mul (3*c)]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

end ATL.Complexity.Adjacent
