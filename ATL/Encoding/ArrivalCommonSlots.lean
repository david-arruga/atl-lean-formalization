import ATL.Encoding.ArrivalCommonSearch

/-! Emit all slots from the restored source, preserving the existing
label and common proposal on the reverse buffer. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
variable {k p u : Nat} (r : Row k p u)

def slots (as : List (Fin k)) := as.flatMap fun i => menu ((pack r).slots i)

def slotCost (as : List (Fin k)) :=
  (as.map fun i => menuCost (indexWidth u) (r.moves i) + 1).sum + 1

theorem emit_slot (i : Fin k) : emit false (r.moves i) = menu ((pack r).slots i) := by
  by_cases h : (r.moves i).length = 1 <;> simp [emit,pack,h] <;> rfl

theorem writeSlots (as : List (Fin k)) (d : Frame) (s b : Word)
    (h : d.width = indexWidth u) (n : d.players = as.length) :
    run (slotCost r as + (d.used+1))
      (state (.players false) d (menus r as ++ s) ⟨[],b⟩ 0 0) =
      state .flush d.restored s ⟨[],(slots r as).reverse ++ b⟩ 0 0 := by
  induction as generalizing d b with
  | nil =>
    rw [slotCost,List.map_nil,List.sum_nil,add]
    obtain ⟨o,q,p',k',z,w⟩ := d
    change k' = 0 at n
    subst k'
    exact restorePlayers false ⟨o,q,p',0,z,w⟩ s ⟨[],b⟩
  | cons i is ih =>
    have pos : 0 < d.players := by rw [n]; simp
    rw [show menus r (i::is) = menu (r.moves i) ++ menus r is by rfl,
      show slots r (i::is) = menu ((pack r).slots i) ++ slots r is by rfl,
      List.append_assoc,show slotCost r (i::is) + (d.used+1) =
        menuCost (indexWidth u) (r.moves i) + (slotCost r is + (d.bump.used+1)) by
          simp only [slotCost,List.map_cons,List.sum_cons,Frame.bump]; omega,
      add,player _ _ _ _ _ _ h pos,← bumped d pos,emit_slot,List.reverse_append,
      List.append_assoc]
    exact ih d.bump ((menu ((pack r).slots i)).reverse ++ b) h (by simp [Frame.bump,n])

def ordinary := r.labels.toList ++ menus r (List.finRange k)

def front := r.labels.toList ++ commonBits r (List.finRange k)

def compact := front r ++ slots r (List.finRange k)

theorem ordinary_eq (hp : 0 < p) :
    ordinary r = (RowPass.inputField k p u hp).bits r := rfl

theorem compact_eq (hp : 0 < p) :
    compact r = (RowPass.outputField k p u hp).bits (pack r) := by
  rw [compact,front,List.append_assoc]
  change _ = r.labels.toList ++ (proposal (pack r).targets ++ slots r (List.finRange k))
  have g : commonBits r (List.finRange k) = proposal (pack r).targets := by
    unfold commonBits pack select
    dsimp only
    cases (List.finRange k).find? (fun i => (r.moves i).length == 1) <;> rfl
  rw [g]

def searchTime := labelCost p + (seekCost r (List.finRange k) + returnCost 0 p)

theorem search (d : Frame) (s : Word) (h : d.width = indexWidth u)
    (n : d.players = k) (v : d.labels = p) (e : d.used = 0) :
    run (searchTime r) (state (.labels true) d (ordinary r ++ s) ⟨[],[]⟩ 0 0) =
      state (.labels false) d (ordinary r ++ s) ⟨[],(front r).reverse⟩ 0 0 := by
  have g := seek r (List.finRange k) d r.labels.toList s r.labels.toList.reverse h
    (by simpa using n)
  rw [Vector.length_toList,e,show d.restored = d by cases d; simp_all [Frame.restored]] at g
  rw [searchTime,add,ordinary,List.append_assoc,← congrArg labelCost v,labels _ _ _ _ _ (by simp [v])]
  simpa [Log.write,record,front,v] using g

def slotTime := labelCost p + (slotCost r (List.finRange k) + (0+1))

theorem writeRow (d : Frame) (s : Word) (h : d.width = indexWidth u)
    (n : d.players = k) (v : d.labels = p) (e : d.used = 0) :
    run (slotTime r) (state (.labels false) d (ordinary r ++ s) ⟨[],(front r).reverse⟩ 0 0) =
      state .flush d s ⟨[],(compact r).reverse⟩ 0 0 := by
  have g := writeSlots r (List.finRange k) d s (front r).reverse h (by simpa using n)
  rw [e,show d.restored = d by cases d; simp_all [Frame.restored]] at g
  rw [slotTime,add,ordinary,List.append_assoc,← congrArg labelCost v,labels _ _ _ _ _ (by simp [v])]
  simpa [Log.write,record,compact] using g

end ATL.Encoding.Listed.Forward.Common.Scanner
