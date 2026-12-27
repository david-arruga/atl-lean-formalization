import ATL.Complexity.ATSPrintIndexStream

/-! Composition rule for length-prefixed output. The same constructor
can be applied at the proposal, menu and row levels. Only the records
present in the supplied list need a bound and a child specification. -/
namespace ATL.Complexity.ATSPrintIndex.Frame
open Encoding ATSStack

theorem pending (w p : Word) : Boundary ((frame w).reverse ++ p) := by
  rw [frame,List.reverse_append]
  exact .inr ⟨_,rfl⟩

variable {Q K α : Type} [DecidableEq K]
  (P : Program Q K Bool) (R : Ports K) (B : Stacks K Bool)

local notation "box" => atBody (Q := Q) R B
local notation "go" => Program.Path (wrap P R)

theorem one (s p c t w out : Word) (cost : Nat) (h : Boundary p) (e : Writes P R B w out cost) :
    go (box .next s ((frame w).reverse ++ p) c [] t)
      (3*w.length+cost+4)
      (box .next (frame w ++ s) p (true :: c) [] (out ++ t)) := by
  obtain ⟨q,a,u⟩ := e t
  have x : go (box .next s (false :: ((payload w).reverse ++ p)) c [] t) 1
      (box .tag (false :: s) ((payload w).reverse ++ p) c [] t) :=
    .step (ext rfl rfl rfl rfl rfl)
  have y := pull P R B w (false :: s) p c [] t h
  rw [List.append_nil] at y
  have j := lift_path P R (payload w ++ (false :: s)) p c u
  have k := returned P R B (payload w ++ (false :: s)) p c w (out ++ t) q a
  have d := clear P R B (payload w ++ (false :: s)) p (true :: c) w (out ++ t)
  have f : frame w = payload w ++ [false] := rfl
  rw [f,List.reverse_append,List.append_assoc,List.append_assoc]
  exact ((((x.trans y).trans j).trans k).trans d).mono (by omega)

variable (wire emit : α → Word) (width cost : Nat)

theorem batch (xs : List α) (s p c t : Word) (h : Boundary p)
    (bound : ∀ a ∈ xs, (wire a).length ≤ width)
    (child : ∀ a ∈ xs, Writes P R B (wire a) (emit a) cost) :
    go (box .next s ((stream wire xs).reverse ++ p) c [] t)
      (xs.length*(3*width+cost+4))
      (box .next (stream wire xs ++ s) p (unary xs.length ++ c) [] (xs.flatMap emit ++ t)) := by
  induction xs generalizing p with
  | nil => exact (Program.Path.refl _).mono (by omega)
  | cons a xs ih =>
    rw [List.forall_mem_cons] at bound child
    have r := ih ((frame (wire a)).reverse ++ p) (pending ..) bound.2 child.2
    have j := one P R B (stream wire xs ++ s) p (unary xs.length ++ c) (xs.flatMap emit ++ t)
      (wire a) (emit a) cost h child.1
    have eq : stream wire (a :: xs) = frame (wire a) ++ stream wire xs := List.flatMap_cons
    simp only [eq,List.reverse_append,List.flatMap_cons,List.append_assoc,List.length_cons]
    exact (r.trans j).mono (by rw [Nat.add_mul xs.length 1,Nat.one_mul]; have := bound.1; omega)

theorem stream_bound (xs : List α) (bound : ∀ a ∈ xs, (wire a).length ≤ width) :
    (stream wire xs).length ≤ xs.length*(2*width+1) := by
  induction xs with
  | nil => simp [stream]
  | cons a xs ih =>
    rw [List.forall_mem_cons] at bound
    have h := ih bound.2
    have eq : stream wire (a :: xs) = frame (wire a) ++ stream wire xs := List.flatMap_cons
    rw [eq,List.length_append,frame_length,List.length_cons,Nat.add_mul xs.length 1,Nat.one_mul]
    have := bound.1
    omega

theorem list (xs : List α) (bound : ∀ a ∈ xs, (wire a).length ≤ width)
    (child : ∀ a ∈ xs, Writes P R B (wire a) (emit a) cost) :
    Writes (wrap P R) R.up (R.base B) (stream wire xs)
      (putHeader xs.length [] ++ xs.flatMap emit) (xs.length*(5*width+cost+6)+3) := by
  intro t
  refine ⟨.done true,rfl,?_⟩
  rw [load_up,load_up,List.append_assoc]
  have x := flip P R B (stream wire xs) [] t
  have y := batch P R B wire emit width cost xs [] [] [] t (.inl rfl) bound child
  rw [List.append_nil (as := stream wire xs),List.append_nil (as := unary xs.length)] at y
  have j := finish_header P R B (stream wire xs) (xs.flatMap emit ++ t) xs.length
  exact ((x.trans y).trans j).mono (by
    have h := stream_bound wire width xs bound
    rw [show 5*width+cost+6 = (2*width+1)+(3*width+cost+4)+1 by omega,
      Nat.mul_add xs.length ((2*width+1)+(3*width+cost+4)) 1,Nat.mul_one,Nat.mul_add xs.length (2*width+1)]
    omega)

end ATL.Complexity.ATSPrintIndex.Frame
