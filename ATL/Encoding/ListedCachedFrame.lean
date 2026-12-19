import ATL.Encoding.ListedHeaderBind

namespace ATL.Encoding.Listed.Wire.Pull.Header
open Arithmetic Local

def rowUsing {q : Nat} (read : Word → Job (Fin q)) (k p : Nat) (u : Word) :
    Job (Row k p q) :=
  let proposal := fun w => bindJ (free (unary w)) (collect false read)
  let menu := fun w => bindJ (bindJ (free (unary w)) (collect true proposal)) fun xs r =>
    free (if h : 0 < xs.length then pureT (⟨xs,h⟩ : Menu q) r else failT)
  bindJ (bindJ (label p u) fun l v =>
    bindJ (packJ menu k v) fun ms r => free (pureT (l,ms) r)) fun a r =>
      free (pureT ⟨a.1,fun i => (a.2 i).val,fun i => (a.2 i).property⟩ r)

theorem row_eq {q : Nat} (c : Cache q) (k p : Nat) :
    rowUsing (cached c) k p = rowJ k p q := by
  rw [cached_eq]
  rfl

structure Ready where
  game : Frame
  atoms : Cache game.atoms.val

def body (k p q : Block.Positive) (atoms : Cache p.val) (states : Cache q.val)
    (u : Word) : Job Ready :=
  let read := cached states
  bindJ (read u) fun s v =>
  bindJ (packJ (rowUsing read k.val p.val) q.val v) fun rs r =>
    free (pureT ⟨⟨k,p,q,s,rs⟩,atoms⟩ r)

theorem body_eq (k p q : Block.Positive) (a : Cache p.val) (s : Cache q.val) (w : Word) :
    project Ready.game (body k p q a s w) =
      bindJ (idx q.val w) fun i v =>
      bindJ (packJ (rowJ k.val p.val q.val) q.val v) fun rs r =>
        free (pureT ⟨k,p,q,i,rs⟩ r) := by
  simp only [body,project_bind,cached_eq]
  rfl

def prepareFrame (u : Word) : Job Ready × Nat :=
  stage u fun k _ a =>
  stage a fun p atoms b =>
  stage b fun q states c =>
    (body k p q atoms states c,0)

theorem frame_eq (u : Word) : project Ready.game (prepareFrame u).1 = frameJ u := by
  unfold prepareFrame frameJ
  apply stage_project
  intro k _ a
  apply stage_project
  intro p atoms b
  apply stage_project
  intro q states c
  exact body_eq ..

theorem frame_extra (u : Word) : (prepareFrame u).2 ≤ 4*u.length := by
  unfold prepareFrame
  apply stage_bound
  intro k _ a
  apply stage_bound
  intro p atoms b
  apply stage_bound
  intro q states c
  exact Nat.zero_le _

def tokenUsing {p : Nat} (read : Word → Job (Fin p)) (k : Nat) (u : Word) : Job Nat :=
  match u with
  | false :: false :: false :: r =>
    let j := read r
    ⟨tagCost (payload 0 j.trace),j.work⟩
  | _ => free (token k p u)

def treeUsing {p : Nat} (read : Word → Job (Fin p)) (k : Nat) : Nat → Nat → Word → Job Bool
  | _, 0, u => free (pureT u.isEmpty u)
  | 0, _+1, u => free (pureT false u)
  | t+1, m+1, u => bindJ (tokenUsing read k u) fun a => treeUsing read k t (m+a)

theorem tree_eq {p : Nat} (c : Cache p) (k t m : Nat) (u : Word) :
    treeUsing (cached c) k t m u = tree k p t m u := by
  induction t generalizing m u with
  | zero => cases m <;> rfl
  | succ t ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [treeUsing,tree]
      have h : tokenUsing (cached c) k u = tokenJ k p u := by rw [cached_eq]; rfl
      rw [h]
      congr 1
      funext a v
      exact ih _ _

end ATL.Encoding.Listed.Wire.Pull.Header
