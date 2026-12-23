import ATL.Encoding.ArrivalCommonOptimal
import ATL.Complexity.Transducer

/-! Any word recovering the exact numbered expansion in the common
format must pay the minimal bit cost. This does not quantify over
arbitrary encodings or merely bisimilar expansions. -/
namespace ATL.Encoding.Listed.Forward.Common.Minimum

def Presents (g : Bare.Game) (w : Word) : Prop :=
  ∃ d r, read w = some (d,r) ∧ Bare.expand (restore d) = Bare.expand (Bare.table g)

theorem shortest (g : Bare.Game) : Presents g (encode (compact g)) ∧
    ∀ w, Presents g w → (encode (compact g)).length ≤ w.length := by
  constructor
  · exact ⟨_,[],(read_iff ..).mpr (List.append_nil _).symm,congrArg Bare.expand (exact_table g)⟩
  · rintro w ⟨d,r,h,e⟩
    rw [(read_iff ..).mp h,List.length_append]
    exact Nat.le_trans (rekey g d e).2 (Nat.le_add_right _ _)

theorem physical (g : Bare.Game) :
    let w := encode (compact g)
    let x := LinearOutput.start (Bare.bits g)
    let t := LinearOutput.time g
    (LinearOutput.after t x).tape = LinearOutput.located w 0 ∧
    (∀ n, (LinearOutput.after n x).phase = some .done ↔ t ≤ n) ∧
    t ≤ 1379 * N g ^ 3 ∧ Presents g w ∧ ∀ v, Presents g v → w.length ≤ v.length :=
  ⟨(LinearOutput.physical g).1,(LinearOutput.physical g).2,LinearOutput.cubic g,shortest g⟩

theorem sharp (cutoff : Nat) :
    ∃ g : Bare.Game, cutoff ≤ N g ∧
      ∀ w, Presents g w → N g * (indexWidth (N g))^2 ≤ 256 * w.length := by
  obtain ⟨g,b,h,_⟩ := tight cutoff
  exact ⟨g,b,fun w e => Nat.le_trans h (Nat.mul_le_mul_left _ ((shortest g).2 w e))⟩

theorem obstruction (C cutoff : Nat) :
    ∃ g : Bare.Game, g.players.val = 1 ∧ g.atoms.val = 1 ∧ g.states.val = 1 ∧
      cutoff ≤ N g ∧ cutoff < (Bare.attach g).game.transitionCount ∧
      ∀ {n a} (T : Complexity.Transducer n a) (input : Word) (t : Nat),
        Presents g (T.output input t) →
        C * g.states.val^2 * (Bare.attach g).game.transitionCount < t := by
  obtain ⟨g,k,p,q,b,m,o⟩ := output_obstruction C cutoff
  exact ⟨g,k,p,q,b,m,fun T input t h =>
    Nat.lt_of_lt_of_le o (Nat.le_trans ((shortest g).2 _ h) (T.output_length input t))⟩

end ATL.Encoding.Listed.Forward.Common.Minimum
