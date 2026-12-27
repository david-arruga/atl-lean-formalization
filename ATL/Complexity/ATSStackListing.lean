import ATL.Complexity.ATSStack

/-! Numbering for finite control and tape symbols. Choices of enumerations
and indices belong to the fixed transition table, independent of input. -/
namespace ATL.Complexity.ATSStack
namespace Listing

variable {A B : Type}

instance : Listing Bool where
  data := [false,true]
  mem b := by cases b <;> simp

instance (n : Nat) : Listing (Fin n) where
  data := List.finRange n
  mem := List.mem_finRange

instance : Listing Unit where
  data := [()]
  mem _ := by simp

instance [Listing A] : Listing (Option A) where
  data := none :: (data (A := A)).map some
  mem x := by cases x <;> simp [mem]

instance [Listing A] [Listing B] : Listing (A × B) where
  data := (data (A := A)).flatMap fun a => (data (A := B)).map (Prod.mk a)
  mem x := List.mem_flatMap.mpr ⟨x.1,mem _,List.mem_map.mpr ⟨x.2,mem _,rfl⟩⟩

instance [Listing A] [Listing B] : Listing (A ⊕ B) where
  data := (data (A := A)).map Sum.inl ++ (data (A := B)).map Sum.inr
  mem x := by cases x <;> simp [mem]

instance [Listing A] : Listing (Op A) where
  data := [.stay,.pop] ++ (data (A := A)).map Op.push ++ (data (A := A)).map Op.replace
  mem x := by cases x <;> simp [mem]

instance (n : Nat) : Listing (Symbol n) where
  data := [.blank,.input false,.input true] ++ (List.finRange n).map Symbol.work
  mem x := by
    cases x with
    | blank => simp
    | input b => cases b <;> simp
    | work i => simp [List.mem_finRange]

instance : Nonempty (Op A) := ⟨.stay⟩

private def tables [DecidableEq A] [Listing B] (b : B) : List A → List (A → B)
  | [] => [fun _ => b]
  | x :: xs => (tables b xs).flatMap fun g => (data (A := B)).map fun y i =>
      if i = x then y else g i

private theorem covers [DecidableEq A] [Listing B] (b : B) (f : A → B) (xs : List A) :
    ∃ g ∈ tables b xs, ∀ i ∈ xs, g i = f i := by
  induction xs with
  | nil => exact ⟨fun _ => b, by simp [tables], by simp⟩
  | cons x xs ih =>
    obtain ⟨g,h,w⟩ := ih
    refine ⟨fun i => if i = x then f x else g i,
      List.mem_flatMap.mpr ⟨g,h,List.mem_map.mpr ⟨f x,mem _,rfl⟩⟩,?_⟩
    intro i hi
    dsimp only
    split
    · subst i; rfl
    · exact w i ((List.mem_cons.mp hi).resolve_left (by assumption))

/-- The nonempty target hypothesis is used only to fill unvisited slots. -/
noncomputable instance [Listing A] [Listing B] [Nonempty B] : Listing (A → B) := by
  classical
  let b := Classical.choice (inferInstance : Nonempty B)
  refine ⟨tables b (data (A := A)),?_⟩
  intro f
  obtain ⟨g,h,w⟩ := covers b f (data (A := A))
  exact (funext fun i => w i (mem _)) ▸ h

@[instance_reducible] def ofMap [Listing A] (f : A → B) (h : Function.Surjective f) : Listing B where
  data := data.map f
  mem y := by
    obtain ⟨x,rfl⟩ := h y
    exact List.mem_map.mpr ⟨_,mem _,rfl⟩

def size (A : Type) [Listing A] := (data (A := A)).length

noncomputable def code [Listing A] (x : A) : Fin (size A) :=
  Classical.choose (List.get_of_mem (mem x))

def read [Listing A] (i : Fin (size A)) : A := data.get i

@[simp] theorem read_code [Listing A] (x : A) : read (code x) = x :=
  Classical.choose_spec (List.get_of_mem (mem x))

end Listing
end ATL.Complexity.ATSStack
