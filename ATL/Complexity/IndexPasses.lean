import ATL.Complexity.EndpointBanks

/-! Build both directions by two calls, including zeroing every row,
reading both endpoints on each pass and the final stopping tests. -/
namespace ATL.Complexity.IndexPasses
open IndexMemory IndexKernel IndexBuild IndexRun EndpointBanks WorklistMap WordPath
variable {n : Nat} (a : Input) (E B : Nat) (s : Store)
local notation "F" => machine a E
local notation "R" => machine (swap a) E

theorem passes (es : Edges n) (input : Holds a es)
    (room : n ≤ B) (le : es.length ≤ E) (cap : E ≤ B) :
    let t := load (init s n) es
    Path F B ⟨.reset n,s.out⟩ (3*n+1+11*es.length) ⟨.test es.length,t.out⟩ ∧
    Path R B ⟨.reset n,s.incoming⟩ (3*n+1+11*es.length) ⟨.test es.length,t.incoming⟩ := by
  induction es with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,load]
    exact ⟨(reset a E B s n room).1,(reset (swap a) E B s n room).2⟩
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    rw [Holds] at input
    rw [List.length_cons] at le
    obtain ⟨p,q⟩ := ih input.2.2 (by omega)
    have h := correct s es
    obtain ⟨d,c⟩ := h.1 u
    obtain ⟨g,f⟩ := h.2 v
    have hc := limit c
    have hf := limit f
    have ul : u.val ≤ B := by omega
    have vl : v.val ≤ B := by omega
    simp only [List.length_cons,load]
    rw [show 3*n+1+11*(es.length+1) = 3*n+1+11*es.length+11 by omega]
    exact ⟨join p (one a E B _ _ _ _ le cap input.1 input.2.1 ul vl hc.1 (by omega)),
      join q (one (swap a) E B _ _ _ _ le cap input.2.1 input.1 vl ul hf.1 (by omega))⟩

def ticks (n e : Nat) := 3*n+11*e+2

theorem complete (es : Edges n) (input : Holds a es) (room : n ≤ B) (cap : es.length ≤ B) :
    ∃ t, Correct t es ∧
      Path (machine a es.length) B ⟨.reset n,s.out⟩ (ticks n es.length) ⟨.done,t.out⟩ ∧
      Path (machine (swap a) es.length) B ⟨.reset n,s.incoming⟩
        (ticks n es.length) ⟨.done,t.incoming⟩ := by
  obtain ⟨p,q⟩ := passes a es.length B s es input room (Nat.le_refl _) cap
  rw [show ticks n es.length = 3*n+1+11*es.length+1 by unfold ticks; omega]
  exact ⟨_,correct s es,join p (finish _ _ _ _ cap),join q (finish _ _ _ _ cap)⟩

end ATL.Complexity.IndexPasses
