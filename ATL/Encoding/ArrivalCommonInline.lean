import ATL.Encoding.ArrivalCommonStageRatio

/-! Embed a plain dictionary without sharing any singleton. The same
normalized agreement certificate can now be used at the intermediate
tape boundary, without assuming that a compressor ran. -/
namespace ATL.Encoding.Listed.Forward.Common.Savings
open Minimum

def literal (d : Bare.Table) : Table :=
  ⟨d.players,d.atoms,d.states,d.keys,d.start,d.ref,
    fun i => ⟨(d.dict i).labels,[],(d.dict i).moves⟩⟩

theorem resolve_literal (d : Bare.Table) (i : Fin d.keys.val) (a : Fin d.players.val) :
    resolve ((literal d).dict i) a = (d.dict i).moves a := by
  change (if (d.dict i).moves a = [] then _ else _) = _
  rw [if_neg (List.ne_nil_of_length_pos ((d.dict i).positive a))]
  rfl

theorem restore_literal (d : Bare.Table) : restore (literal d) = d := by
  let replace (f : Fin d.keys.val → Row d.players.val d.atoms.val d.states.val) :=
    {d with dict := f}
  have eq (i : Fin d.keys.val) : unpack ((literal d).dict i) = d.dict i := by
    have e := funext (resolve_literal d i)
    have ext {k p u} (r t : Row k p u) (l : r.labels = t.labels) (m : r.moves = t.moves) : r = t := by
      cases r; cases t; simp_all
    exact ext _ _ rfl e
  exact congrArg replace (funext eq)

def agrees (x : GameInput) (d : Bare.Table) (code : Id x → Fin d.states.val)
    (player : Player x → Fin d.players.val) : Prop :=
  ∀ s a, let i := x.game.number (.start s)
    let src := ((Sets.normalize (output x)).rows i).moves a
    let dst := ((Sets.normalize (Bare.expand d)).rows (code i)).moves (player a)
    (Sets.moves (src.map (List.map code))).Perm dst

theorem literal_iff {x : GameInput} {d : Bare.Table} {code : Id x → Fin d.states.val}
    {player : Player x → Fin d.players.val} :
    agrees x d code player ↔ Agrees x (literal d) code player := by
  unfold agrees Agrees
  apply forall_congr'
  intro s
  apply forall_congr'
  intro a
  dsimp only [Sets.normalize,Sets.clean,Bare.expand,restore,unpack]
  erw [resolve_literal d]
  rfl

variable {x : GameInput} {d : Bare.Table} (h : Support x (literal d)) (s : State x)

theorem choices_le :
    choices (row x s).menus ≤ choices (d.dict (h.key s)).menus := by
  apply Nat.le_trans _ (inject_sum h.player h.different
    (fun a => ((d.dict (h.key s)).moves a).length))
  apply GameBounds.sum_mono
  intro a
  have n := h.count s a
  erw [resolve_literal d] at n
  exact Nat.le_trans (Nat.le_of_eq (arity x s a)) n

theorem weight_le :
    (row x s).weight ≤ (d.dict (h.key s)).weight := by
  apply Nat.le_trans _ (inject_sum h.player h.different
    (fun a => mass ((d.dict (h.key s)).moves a)))
  apply GameBounds.sum_mono
  intro a
  have n := h.pay s a
  erw [resolve_literal d] at n
  rw [menu_mass,FiniteCGS.length_jointProfiles]
  exact Nat.le_trans (Nat.le_of_eq (GameBounds.product_eq _)) n

end ATL.Encoding.Listed.Forward.Common.Savings
