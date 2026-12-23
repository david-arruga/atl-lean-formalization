import ATL.Encoding.ArrivalCommonRestore

/-! Stop at the first singleton in the wire order. The cost adds one
player restoration and a complete rewind of each inspected menu,
including the selected one. If the search fails it emits the empty list. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
variable {k p u : Nat} (r : Row k p u)

def menus (as : List (Fin k)) := as.flatMap fun i => menu (r.moves i)

def commonBits (as : List (Fin k)) : Word :=
  match as.find? (fun i => (r.moves i).length == 1) with
  | none => [false]
  | some i => proposal ((r.moves i).head (List.ne_nil_of_length_pos (r.positive i)))

def seekCost : List (Fin k) → Nat
  | [] => 1
  | i::is =>
    menuCost (indexWidth u) (r.moves i) + 1 + (menu (r.moves i)).length +
      if (r.moves i).length = 1 then 0 else seekCost is

theorem player (a : Bool) (d : Frame) (i : Fin k) (s : Word) (l : Log)
    (h : d.width = indexWidth u) (pos : 0 < d.players) :
    let m := r.moves i
    let j : Job := ⟨a,m.length == 1⟩
    run (menuCost (indexWidth u) m) (state (.players a) d (menu m ++ s) l 0 0) =
      state j.next d.bump s (l.append a (menu m) (emit a m)) 0 0 := by
  intro m j
  have g : 0 < m.length := r.positive i
  rw [← h]
  change run (menuCost d.width m) _ = state (Job.next ⟨a,m.length == 1⟩) _ _ _ _ _
  generalize m = ms at *
  cases ms with
  | nil => contradiction
  | cons x xs => exact inspect a d x xs s l h pos

theorem singleton_body (i : Fin k) (h : (r.moves i).length = 1) :
    body (r.moves i) = proposal ((r.moves i).head
      (List.ne_nil_of_length_pos (r.positive i))) := by
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp h
  simp [body,hx]

theorem seek (as : List (Fin k)) (d : Frame) (prev s b : Word)
    (h : d.width = indexWidth u) (n : d.players = as.length) :
    run (seekCost r as + returnCost d.used prev.length)
      (state (.players true) d (menus r as ++ s) ⟨prev.reverse,b⟩ 0 0) =
      state (.labels false) d.restored (prev ++ (menus r as ++ s))
        ⟨[],(commonBits r as).reverse ++ b⟩ 0 0 := by
  induction as generalizing d prev with
  | nil =>
    rw [seekCost,add]
    obtain ⟨o,q,p',k',z,w⟩ := d
    change k' = 0 at n
    subst k'
    exact back ⟨o,q,p',0,z,w⟩ prev s (false::b)
  | cons i is ih =>
    have pos : 0 < d.players := by rw [n]; simp
    have eq := bumped d pos
    rw [show menus r (i::is) = menu (r.moves i) ++ menus r is by rfl,
      List.append_assoc,seekCost,show ∀ z, menuCost (indexWidth u) (r.moves i) + 1 +
        (menu (r.moves i)).length + z + returnCost d.used prev.length =
        menuCost (indexWidth u) (r.moves i) +
        (z + returnCost d.bump.used (prev ++ menu (r.moves i)).length) by
          intro z; rw [List.length_append]; unfold returnCost Frame.bump; dsimp; omega,
      add,player _ _ _ _ _ _ h pos,← eq,← List.append_assoc]
    by_cases hit : (r.moves i).length = 1
    · have c : commonBits r (i::is) = body (r.moves i) := by
        simp [commonBits,hit,singleton_body r i hit]
      rw [if_pos hit,Nat.zero_add,c]
      have g := back d.bump (prev ++ menu (r.moves i)) (menus r is ++ s)
        ((body (r.moves i)).reverse ++ b)
      simpa only [Job.next,beq_iff_eq.mpr hit,Bool.true_and,if_true,emit,if_pos hit,
        Log.append,record,List.reverse_append,List.append_assoc] using g
    · have c : commonBits r (i::is) = commonBits r is := by
        simp [commonBits,hit]
      rw [if_neg hit,c]
      have g := ih d.bump (prev ++ menu (r.moves i)) h (by simp [Frame.bump,n])
      simpa [Job.next,hit,emit,Log.append,record] using g

end ATL.Encoding.Listed.Forward.Common.Scanner
