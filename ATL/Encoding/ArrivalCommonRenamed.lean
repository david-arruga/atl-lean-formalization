import ATL.Encoding.ArrivalCommonNormalized

/-! The minimum and the output-time obstruction apply to prefixes
whose normalized start menus agree under injective renamings. -/
namespace ATL.Encoding.Listed.Forward.Common.Minimum

def Renamed (g : Bare.Game) (w : Word) : Prop :=
  ∃ d r, read w = some (d,r) ∧ g.atoms.val ≤ d.atoms.val ∧
    ∃ (code : Id (Bare.attach g) → Fin d.states.val)
      (player : Player (Bare.attach g) → Fin d.players.val),
      (∀ i j, code i = code j → i = j) ∧ (∀ a b, player a = player b → a = b) ∧
      Agrees (Bare.attach g) d code player

theorem renamed_iff (g : Bare.Game) (w : Word) :
    Renamed g w ↔ ∃ d r, read w = some (d,r) ∧ Nonempty (Match (Bare.attach g) d) := by
  constructor
  · rintro ⟨d,r,h,p,code,player,inj,distinct,e⟩
    exact ⟨d,r,h,⟨ofAgrees p inj distinct e⟩⟩
  · rintro ⟨d,r,h,⟨m⟩⟩
    exact ⟨d,r,h,m.atoms,m.code,m.player,m.faithful,m.different,m.agrees⟩

theorem Renamed.supported {g : Bare.Game} {w : Word} (h : Renamed g w) : Supported g w := by
  obtain ⟨d,r,e,⟨m⟩⟩ := (renamed_iff g w).mp h
  exact ⟨d,r,e,⟨m.support⟩⟩

theorem renamed_minimum (g : Bare.Game) : Renamed g (encode (compact g)) ∧
    ∀ w, Renamed g w → (encode (compact g)).length ≤ w.length :=
  ⟨(renamed_iff _ _).mpr ⟨_,[],(read_iff ..).mpr (List.append_nil _).symm,⟨Match.original g⟩⟩,
    fun w h => (minimum g).2 w h.supported⟩

theorem renamed_obstruction (C cutoff : Nat) :
    ∃ g : Bare.Game, g.players.val = 1 ∧ g.atoms.val = 1 ∧ g.states.val = 1 ∧
      cutoff ≤ N g ∧ cutoff < (Bare.attach g).game.transitionCount ∧
      ∀ {n a} (T : Complexity.Transducer n a) (input : Word) (t : Nat),
        Renamed g (T.output input t) →
        C * g.states.val^2 * (Bare.attach g).game.transitionCount < t := by
  obtain ⟨g,k,p,q,b,m,o⟩ := support_obstruction C cutoff
  exact ⟨g,k,p,q,b,m,fun T input t h => o T input t h.supported⟩

end ATL.Encoding.Listed.Forward.Common.Minimum
