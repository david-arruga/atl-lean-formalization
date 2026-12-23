import ATL.Encoding.ArrivalCommonSupportMass

/-! No change in state names, key assignments or ordering can improve
the common bit length while the weaker support certificate is retained. -/
namespace ATL.Encoding.Listed.Forward.Common.Minimum
open Wire

theorem Support.bound {g : Bare.Game} {d : Table} (h : Support (Bare.attach g) d) :
    (encode (compact g)).length ≤ (encode d).length := by
  let x := Bare.attach g
  let c := compact g
  have k : c.players.val ≤ d.players.val := key_count h.player h.different
  have u : c.states.val ≤ d.states.val := key_count h.code h.faithful
  have q : c.keys.val ≤ d.keys.val := key_count h.key h.separate
  have p : c.atoms.val ≤ d.atoms.val := h.atoms
  have j := Preamble.mono _ _ q
  have w := Preamble.mono _ _ u
  have a : proposals c ≤ proposals d := by
    apply Nat.le_trans _ (inject_sum h.key h.separate (fun i => inlineCount (d.dict i)))
    exact GameBounds.sum_mono (List.finRange x.states.val) _ _ (fun s => (h.row_cost s).1)
  have b : memberships c ≤ memberships d := by
    apply Nat.le_trans _ (inject_sum h.key h.separate (fun i => stored (d.dict i)))
    exact GameBounds.sum_mono (List.finRange x.states.val) _ _ (fun s => (h.row_cost s).2)
  have heads := Nat.mul_le_mul u j
  have keys := Nat.mul_le_mul q (show c.atoms.val + 1 + c.players.val ≤
    d.atoms.val + 1 + d.players.val by omega)
  have bits := Nat.mul_le_mul b (Nat.add_le_add_left w 1)
  change (encode c).length ≤ _
  rw [length,length]
  omega

def Supported (g : Bare.Game) (w : Word) : Prop :=
  ∃ d r, read w = some (d,r) ∧ Nonempty (Support (Bare.attach g) d)

theorem minimum (g : Bare.Game) : Supported g (encode (compact g)) ∧
    ∀ w, Supported g w → (encode (compact g)).length ≤ w.length := by
  constructor
  · exact ⟨_,[],(read_iff ..).mpr (List.append_nil _).symm,⟨canonical g⟩⟩
  · rintro w ⟨d,r,h,⟨e⟩⟩
    rw [(read_iff ..).mp h,List.length_append]
    exact Nat.le_trans e.bound (Nat.le_add_right _ _)

theorem support_sharp (cutoff : Nat) :
    ∃ g : Bare.Game, cutoff ≤ N g ∧
      ∀ w, Supported g w → N g * (indexWidth (N g))^2 ≤ 256 * w.length := by
  obtain ⟨g,b,h,_⟩ := tight cutoff
  exact ⟨g,b,fun w e => Nat.le_trans h (Nat.mul_le_mul_left _ ((minimum g).2 w e))⟩

theorem support_obstruction (C cutoff : Nat) :
    ∃ g : Bare.Game, g.players.val = 1 ∧ g.atoms.val = 1 ∧ g.states.val = 1 ∧
      cutoff ≤ N g ∧ cutoff < (Bare.attach g).game.transitionCount ∧
      ∀ {n a} (T : Complexity.Transducer n a) (input : Word) (t : Nat),
        Supported g (T.output input t) →
        C * g.states.val^2 * (Bare.attach g).game.transitionCount < t := by
  obtain ⟨g,k,p,q,b,m,o⟩ := output_obstruction C cutoff
  exact ⟨g,k,p,q,b,m,fun T input t h =>
    Nat.lt_of_lt_of_le o (Nat.le_trans ((minimum g).2 _ h) (T.output_length input t))⟩

end ATL.Encoding.Listed.Forward.Common.Minimum
