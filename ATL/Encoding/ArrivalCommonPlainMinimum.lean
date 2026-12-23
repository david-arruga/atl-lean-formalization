import ATL.Encoding.ArrivalCommonInline

/-! Any intermediate tape retaining the arrival menus, even under
renamings and reorderings, must pay for each unshared occurrence. -/
namespace ATL.Encoding.Listed.Forward.Common.Savings
open Minimum

def rowLength (d : Bare.Table) (i : Fin d.keys.val) :=
  ((Wire.row _ _ _ d.atoms.property).bits (d.dict i)).length

theorem dict_total (d : Bare.Table) :
    Writer.dictBits d = ((List.finRange d.keys.val).map (rowLength d)).sum := by
  simp only [Writer.dictBits,Shared.dictionary,Field.directory,List.length_flatMap]
  rfl

theorem plain_bound {g : Bare.Game} {d : Bare.Table}
    (h : Support (Bare.attach g) (literal d)) :
    (Bare.encode (Bare.table g)).length ≤ (Bare.encode d).length := by
  let c := Bare.table g
  have k : c.players.val ≤ d.players.val := key_count h.player h.different
  have p : c.atoms.val ≤ d.atoms.val := h.atoms
  have u : c.states.val ≤ d.states.val := key_count h.code h.faithful
  have q : c.keys.val ≤ d.keys.val := key_count h.key h.separate
  have w := Preamble.mono _ _ u
  have refBits := Nat.mul_le_mul u (Preamble.mono _ _ q)
  have bits : Writer.dictBits c ≤ Writer.dictBits d := by
    rw [dict_total,dict_total]
    apply Nat.le_trans _ (inject_sum h.key h.separate (rowLength d))
    apply GameBounds.sum_mono
    intro s
    unfold rowLength
    rw [Wire.row_length,Wire.row_length]
    have a : choices (c.dict s).menus ≤ choices (d.dict (h.key s)).menus := choices_le h s
    have b : (c.dict s).weight ≤ (d.dict (h.key s)).weight := weight_le h s
    have m := Nat.mul_le_mul b (Nat.add_le_add_left w 1)
    omega
  change (Bare.encode c).length ≤ _
  rw [Writer.length,Writer.length]
  omega

def Plain (g : Bare.Game) (w : Word) : Prop :=
  ∃ d r, Bare.read w = some (d,r) ∧ g.atoms.val ≤ d.atoms.val ∧
    ∃ (code : Id (Bare.attach g) → Fin d.states.val)
      (player : Player (Bare.attach g) → Fin d.players.val),
      (∀ i j, code i = code j → i = j) ∧ (∀ a b, player a = player b → a = b) ∧
      agrees (Bare.attach g) d code player

theorem original_plain (g : Bare.Game) : Plain g (Bare.encode (Bare.table g)) := by
  let x := Bare.attach g
  refine ⟨_,[],(Bare.read_iff ..).mpr (List.append_nil _).symm,Nat.le_refl _,
    fun i => i,fun a => a,fun _ _ h => h,fun _ _ h => h,?_⟩
  intro s a
  let i := x.game.number (.start s)
  let m := ((output x).rows i).moves a
  change (Sets.moves ((Sets.moves m).map (List.map id))).Perm (Sets.moves m)
  rw [List.perm_ext_iff_of_nodup (Sets.family _) (Sets.family _)]
  intro t
  rw [image_occurs,Sets.occurs,List.mem_map]
  simp only [List.map_id]

theorem plain_minimum {g : Bare.Game} {w : Word} (ok : Plain g w) :
    (Bare.encode (Bare.table g)).length ≤ w.length := by
  obtain ⟨d,r,e,p,code,player,inj,distinct,h⟩ := ok
  have m : Match (Bare.attach g) (literal d) :=
    ofAgrees p inj distinct (literal_iff.mp h)
  rw [(Bare.read_iff ..).mp e,List.length_append]
  exact Nat.le_trans (plain_bound m.support) (Nat.le_add_right _ _)

end ATL.Encoding.Listed.Forward.Common.Savings
