import ATL.Complexity.LiteralMachine

/-! Framing invariant for nested subtrees. Each return is charged
to the command saving it. The induction stops before inspecting any
pending action belonging to the caller. -/
namespace ATL.Complexity.LiteralMachine
open Encoding ATSStack
variable {x y u v : Word}

def Renders (x u : Word) : Prop :=
  ∀ w p o, Trace (atState 0 (x ++ w) p o) (3*x.length)
    (atState 4 w p (u.reverse ++ o))

theorem terminal : Renders close [] :=
  fun w p o => (leaf w p o).mono (by decide)

theorem Renders.prepend (h : Renders x u) (b : Word) : Renders (copy b ++ x) (b ++ u) := by
  intro w p o
  rw [List.append_assoc,List.reverse_append,List.append_assoc]
  exact ((copying (x ++ w) p o b).trans (h w p _)).mono (by rw [List.length_append]; omega)

theorem Renders.suffix (h : Renders x u) : Renders (push true ++ x) (u ++ zeros) := by
  intro w p o
  rw [List.append_assoc,List.reverse_append,List.append_assoc]
  have e : zeros.reverse = zeros := rfl
  rw [e]
  exact (((save (x ++ w) p o true).trans (h w _ o)).trans (insert w p _)).mono
    (by rw [List.length_append,show (push true).length = 3 from rfl]; omega)

theorem Renders.pair (h : Renders x u) (g : Renders y v) :
    Renders (push false ++ x ++ y) (u ++ v) := by
  intro w p o
  simp only [List.append_assoc,List.reverse_append]
  exact ((((save (x ++ (y ++ w)) p o false).trans (h (y ++ w) _ o)).trans
    (resume (y ++ w) p _)).trans (g w p _)).mono
      (by simp only [List.length_append,show (push false).length = 3 from rfl]; omega)

theorem Renders.done (h : Renders x u) :
    Trace (atState 0 x [] []) (3*x.length+1) (atState 8 [] [] u.reverse) := by
  have a := h [] [] []
  rw [List.append_nil,List.append_nil] at a
  exact a.trans (stop _)

variable {X : Type}
open ATSRetained.Family

theorem render {C : Context X} {d r : X → Word} (h : Emit C d)
    (s : ∀ i, Renders (d i) (r i)) : Emit C r := by
  let link : K → Option Unit := fun k => if k.isNone then some () else none
  have a : Emit C (fun i => (r i).reverse) := by
    apply h.pass program link (some true) 3 1
    intro i l size
    have e : program.enter link (fun _ : Unit => d i) = atState 0 (d i) [] [] := by
      unfold Program.enter atState
      congr 1
      funext j
      rcases j with _|(_|_) <;> rfl
    rw [e,Nat.pow_one]
    exact ⟨_,(s i).done.mono (by have : (d i).length ≤ l := size (); omega),rfl,rfl⟩
  simpa only [List.reverse_reverse] using ATSRetained.Family.reverse a

end ATL.Complexity.LiteralMachine
