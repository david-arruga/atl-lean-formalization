import ATL.Encoding.ListedArrayWriter
import ATL.Encoding.ListedStaging

namespace ATL.Encoding.Listed.Wire.Pull.Local
open ScanCost


def proposals (q : Nat) (u : Word) : Job (List (Fin q)) :=
  bindJ (free (unary u)) (collect false (idx q))

theorem proposals_ok (q : Nat) (u : Word) :
    Fits 4 (proposals q u) (counted (dest q) u) := by
  apply bind_ok (free_ok _)
  exact collect_ok false (idx_ok q) (consumes (dest_ok q)
    (by simp [Field.dest,Block.index,putIndex_length,indexWidth_pos]))

def menuJ (q : Nat) (u : Word) : Job (Menu q) :=
  bindJ (bindJ (free (unary u)) (collect true (proposals q))) fun xs r =>
    free (if h : 0 < xs.length then pureT ⟨xs,h⟩ r else failT)

theorem menu_ok (q : Nat) (u : Word) : Fits 7 (menuJ q u) (choices q u) := by
  unfold menuJ choices counted
  apply bind_ok _ (fun _ _ => free_ok _)
  apply bind_ok (free_ok _)
  exact collect_ok true (proposals_ok q) (consumes (counted_ok (dest_ok q))
    (by intro a; rw [proposal_length]; omega))

def packJ {α : Type} (j : Word → Job α) (n : Nat) (u : Word) : Job (Fin n → α) :=
  let t := bindJ (collect true j n u) fun xs r =>
    free (if h : xs.length = n then pureT (Directory.indexed xs h) r else failT)
  ⟨{t.trace with slots := t.trace.slots + if t.trace.out.1.isSome then n else 0},t.work⟩

theorem pack_ok {α : Type} {d : Nat} {f : Word → Job α} {g : Word → Trace α}
    (h : ∀ u, Fits d (f u) (g u))
    (pos : ∀ u a r, (g u).out.1 = some (a,r) → 0 < (g u).bits)
    (n : Nat) (u : Word) :
    Fits (d+3) (packJ f n u) (directory g n u) := by
  have b := bind_ok (collect_ok true h pos n u)
    (g := fun xs r => if e : xs.length = n then pureT (Field.pack xs e) r else failT)
    (f := fun xs r => free (if e : xs.length = n then pureT (Field.pack xs e) r else failT))
    (fun _ _ => free_ok _)
  simp only [packJ,Directory.indexed_eq]
  refine ⟨?_,b.budget⟩
  simp only [directory,b.erase]

def rowJ (k p q : Nat) (u : Word) : Job (Row k p q) :=
  bindJ (bindJ (label p u) fun l v =>
    bindJ (packJ (menuJ q) k v) fun ms r => free (pureT (l,ms) r)) fun a r =>
      free (pureT ⟨a.1,fun i => (a.2 i).val,fun i => (a.2 i).property⟩ r)

theorem row_ok (k p q : Nat) (u : Word) :
    Fits 10 (rowJ k p q u) (line k p q u) := by
  unfold rowJ line
  apply bind_ok _ (fun _ _ => free_ok _)
  apply bind_ok (widen (label_ok p u) (by decide))
  intro l v
  apply bind_ok _ (fun _ _ => free_ok _)
  exact pack_ok (menu_ok q) (consumes (choices_ok q)
    (by intro a; rw [menu_length]; omega)) k v

def frameJ (u : Word) : Job Frame :=
  bindJ (free (positive u)) fun k a =>
  bindJ (free (positive a)) fun p b =>
  bindJ (free (positive b)) fun q c =>
  bindJ (idx q.val c) fun s v =>
  bindJ (packJ (rowJ k.val p.val q.val) q.val v) fun rs r => free (pureT ⟨k,p,q,s,rs⟩ r)

theorem frame_ok (u : Word) : Fits 13 (frameJ u) (front u) := by
  unfold frameJ front
  apply bind_ok (free_ok _)
  intro k a
  apply bind_ok (free_ok _)
  intro p b
  apply bind_ok (free_ok _)
  intro q c
  apply bind_ok (widen (idx_ok q.val c) (by decide))
  intro s v
  apply bind_ok _ (fun _ _ => free_ok _)
  exact pack_ok (row_ok k.val p.val q.val)
    (consumes (line_ok k.val p.val q.val p.property)
      (by intro a; rw [row_length]; have := p.property; omega)) q.val v

end ATL.Encoding.Listed.Wire.Pull.Local
