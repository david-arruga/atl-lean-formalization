import ATL.Complexity.HardField

/-! Each bit is forced on every child meeting a common tag. This
prevents satisfying different address bits at different children. -/
namespace ATL.Complexity.HardStep
open HardLogic HardField HardAddress Circular

variable {p : Nat}
def force (guard value : F p) (a : Fin p) :=
  both (imp value (ax (imp guard (.atom a))))
    (imp (.neg value) (ax (imp guard (.neg (.atom a)))))

def rule (f : Field p) (d : Nat) (guard : F p) (value : Nat → F p) :=
  every (f 0) (List.range d) fun j => force guard (value j) (f j)

def clock (f : Field p) (d : Nat) :=
  rule f d (top (f 0)) fun j => change f j false

def move (f : Field p) (d : Nat) (guard : F p) (t : Tag) :=
  rule f (d+2) guard fun j => match t with
    | .left => change f j false
    | .center => .atom (f j)
    | .right => change f j true

variable {S : Type} (G : Graph S p) (s : S) (f : Field p) (d : Nat)

theorem force_iff (g z : F p) (a : Fin p) :
    sat G s (force g z a) ↔ ∀ u, G.edge s u → sat G u g → (G.label u a ↔ sat G s z) := by
  simp only [force,conj,implies,ax_iff,atom,neg]
  grind

theorem rule_iff (g : F p) (z : Nat → F p) (x : Nat)
    (hz : ∀ j < d, sat G s (z j) ↔ x.testBit j = true) :
    sat G s (rule f d g z) ↔ ∀ u, G.edge s u → sat G u g → Holds G u f d x := by
  simp only [rule,all_iff,List.mem_range,force_iff,Holds]
  exact ⟨fun h u edge ok j lt => (h j lt u edge ok).trans (hz j lt),
    fun h j lt u edge ok => (h u edge ok j lt).trans (hz j lt).symm⟩

theorem clock_iff (x : Nat) (h : Holds G s f d x) (pos : 0 < x) :
    sat G s (clock f d) ↔ ∀ u, G.edge s u → Holds G u f d (x-1) := by
  unfold clock
  rw [rule_iff G s f d _ _ (x-1) (fun j lt => by
    rw [HardBits.decrement _ _ pos,change_iff G s f d x h j lt])]
  simp

theorem move_iff (i : Index (horizon d)) (h : Holds G s f (d+2) i.val) (g : F p) (t : Tag) :
    sat G s (move f d g t) ↔
      ∀ u, G.edge s u → sat G u g → Holds G u f (d+2) (offset i t).val := by
  apply rule_iff
  intro j lt
  rw [HardAddress.correct d i j lt t]
  cases t with
  | left => exact change_iff G s f _ _ h j lt false
  | center => exact h j lt
  | right => exact change_iff G s f _ _ h j lt true

end ATL.Complexity.HardStep
