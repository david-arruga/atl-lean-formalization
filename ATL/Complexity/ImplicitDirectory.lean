import ATL.Complexity.ImplicitEvalPhysical

/-! Physical access to an arbitrary row of a successfully parsed game. The formula stays on the tape. -/
namespace ATL.Complexity.Implicit.Access
open Encoding Guarded ATSPromise ATSRetained.Family Implicit.Stream

theorem item {A : Type} (f : Listed.Field A) {jump : Nat → Word → Word}
    (h : Checked.Boundary f jump) (xs : List A) (i : Fin xs.length) (w : Word) :
    jump i.val (xs.flatMap f.bits ++ w) =
      f.bits (xs.get i) ++ ((xs.drop (i.val+1)).flatMap f.bits ++ w) := by
  rw [View.split f.bits xs i.val w]
  have e := h (xs.take i.val) ((xs.drop i.val).flatMap f.bits ++ w)
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt i.isLt)] at e
  rw [e,View.front _ _ _ i.isLt]
  rfl

theorem indexed {A : Type} {n : Nat} (f : Listed.Field A) {jump : Nat → Word → Word}
    (h : Checked.Boundary f jump) (d : Fin n → A) (i : Fin n) (w : Word) :
    jump i.val ((f.directory n).bits d ++ w) =
      f.bits (d i) ++ ((((List.finRange n).map d).drop (i.val+1)).flatMap f.bits ++ w) := by
  have e := item f h ((List.finRange n).map d) ⟨i.val,by simp⟩ w
  simp only [List.flatMap_map] at e
  simpa [Listed.Field.directory] using e

structure Frame {X : Type} (C : Context X) (s : X → Guarded.Input) (w : X → Word) : Prop where
  players : Num C (fun x => (s x).players.val)
  atoms : Num C (fun x => (s x).atoms.val)
  states : Num C (fun x => (s x).states.val)
  start : Num C (fun x => (s x).start.val)
  data : Emit C (fun x => Validate.bodyOf (s x) ++ w x)

variable {X : Type} {C : Context X} {s : X → Guarded.Input} {w : X → Word}

theorem frame (h : Emit C (fun x => Wire.frame.bits (s x) ++ w x)) : Frame C s w := by
  simp only [Validate.format] at h
  obtain ⟨a,u⟩ := Header.read h
  obtain ⟨b,v⟩ := Header.read u
  obtain ⟨c,t⟩ := Header.read v
  obtain ⟨i,d⟩ := Address.read (i:=fun x => (s x).start) c t
  exact ⟨a,b,c,i,d⟩

theorem Frame.up (v : Frame C s w) {n : X → Nat} (h : Num C n) :
    Frame (extend h) (fun u => s u.1) (fun u => w u.1) :=
  ⟨lift h v.players,lift h v.atoms,lift h v.states,lift h v.start,lift h v.data⟩

def rest (s : Guarded.Input) (i : Fin s.states.val) (w : Word) :=
  lines s.atoms.property (((List.finRange s.states.val).map s.rows).drop (i.val+1)) ++ w

theorem Frame.skip (v : Frame C s w) {n : X → Nat} (h : Num C n) :
    Emit C (fun x => pastRows (s x).players.val (s x).atoms.val (s x).states.val (n x)
      (Validate.bodyOf (s x) ++ w x)) :=
  Stream.total .rows v.data h v.atoms v.players (constant C 0)
    (Address.width v.players (fun x => (s x).players.property))
    (Address.width v.states (fun x => (s x).states.property))

theorem Frame.tail (v : Frame C s w) : Emit C w := by
  simpa only [Validate.afterRows] using v.skip v.states

theorem Frame.atRow (v : Frame C s w) {i : (x : X) → Fin (s x).states.val}
    (h : Num C (fun x => (i x).val)) :
    Emit C (fun x => (Wire.row _ _ _ (s x).atoms.property).bits ((s x).rows (i x)) ++
      rest (s x) (i x) (w x)) := by
  have e (x : X) := indexed _ (rowBoundary _ _ _ (s x).atoms.property)
    (s x).rows (i x) (w x)
  have d := v.skip h
  unfold Validate.bodyOf Wire.rows at d
  simp only [e] at d
  exact d

end ATL.Complexity.Implicit.Access
