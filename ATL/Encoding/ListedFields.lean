import ATL.Encoding.ListedBudget
import ATL.Encoding.GameCost

/-! Field-counting prefix readers. A directory is materialized by one
list-to-array conversion, so its projections do not chase a chain of
function updates. The counters here count attempts, not machine steps. -/
namespace ATL.Encoding.Listed
open ScanCost

structure Field (α : Type) where
  bits : α → Word
  run : Word → Run α
  exactRead : ∀ w a r, (run w).1 = some (a,r) ↔ w = bits a ++ r
  bounded : ∀ w, Bounded w (run w)

namespace Field
variable {α : Type} (c : Field α)

theorem roundTrip (a : α) (r : Word) : (c.run (c.bits a ++ r)).1 = some (a,r) :=
  (c.exactRead ..).mpr rfl

def count : Field Nat where
  bits n := putHeader n []
  run w := attempt (readHeader w)
  exactRead w n r := by simp [attempt, readHeader_iff, ← putHeader_append]
  bounded w := by
    apply charge
    intro n r h
    rw [(readHeader_iff ..).mp h, putHeader_length]
    omega

def positive : Field Block.Positive :=
  ⟨Block.positive.bits, header, Block.positive.exactRead, header_bound⟩

def dest (q : Nat) : Field (Fin q) where
  bits := (Block.index q).bits
  run w := attempt ((Block.index q).read w)
  exactRead := (Block.index q).exactRead
  bounded w := by
    apply charge
    intro t r h
    rw [((Block.index q).exactRead ..).mp h]
    simp [Block.index, putIndex_length, indexWidth_pos]

def labels (p : Nat) (hp : 0 < p) : Field (Vector Bool p) where
  bits := Vector.toList
  run w := attempt (readMask p w)
  exactRead := readMask_iff
  bounded w := by
    apply charge
    intro x r h
    rw [(readMask_iff ..).mp h]
    simpa using hp

def readN : Nat → Word → Run (List α)
  | 0, w => success [] w
  | n+1, w => step (c.run w) fun a u =>
      step (readN n u) fun xs r => success (a :: xs) r

theorem readN_bound (n : Nat) (w : Word) : Bounded w (c.readN n w) := by
  induction n generalizing w with
  | zero => exact success_bound ..
  | succ n ih =>
    exact compose (c.bounded w) fun _ u => compose (ih u) fun _ _ => success_bound ..

theorem readN_iff (n : Nat) (w : Word) (xs : List α) (r : Word) :
    (c.readN n w).1 = some (xs,r) ↔ xs.length = n ∧ w = xs.flatMap c.bits ++ r := by
  induction n generalizing xs w with
  | zero => cases xs <;> simp [readN,success]
  | succ n ih =>
    simp only [readN, erase, Option.bind_eq_some_iff, success, Option.some.injEq]
    constructor
    · rintro ⟨⟨a,u⟩,ha,⟨ys,v⟩,hy,e⟩
      cases e
      obtain ⟨len,hr⟩ := (ih ..).mp hy
      dsimp only at hr
      rw [(c.exactRead ..).mp ha, hr]
      simp [len]
    · cases xs with
      | nil => simp
      | cons a xs =>
        rintro ⟨len,rfl⟩
        rw [List.flatMap_cons, List.append_assoc]
        exact ⟨(a,_), c.roundTrip .., (xs,r), (ih ..).mpr ⟨Nat.succ.inj len,rfl⟩, rfl⟩

def list : Field (List α) where
  bits xs := count.bits xs.length ++ xs.flatMap c.bits
  run w := step (count.run w) c.readN
  exactRead w xs r := by
    rw [erase, Option.bind_eq_some_iff, List.append_assoc]
    constructor
    · rintro ⟨⟨n,u⟩,hn,h⟩
      obtain ⟨rfl,rfl⟩ := (c.readN_iff ..).mp h
      exact (count.exactRead ..).mp hn
    · rintro rfl
      exact ⟨(_, _), count.roundTrip .., (c.readN_iff ..).mpr ⟨rfl,rfl⟩⟩
  bounded w := compose (count.bounded w) (fun n u => c.readN_bound n u)

def pack {n : Nat} (xs : List α) (h : xs.length = n) : Fin n → α :=
  let v : Vector α n := ⟨xs.toArray, by simp [h]⟩
  fun i => v[i.val]

theorem pack_map {n : Nat} (f : Fin n → α) :
    pack ((List.finRange n).map f) (by simp) = f := by
  funext i
  simp [pack, Vector.getElem_mk]

theorem map_pack {n : Nat} (xs : List α) (h : xs.length = n) :
    (List.finRange n).map (pack xs h) = xs := by
  subst n
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [pack, Vector.getElem_mk]

def directory (n : Nat) : Field (Fin n → α) where
  bits f := (List.finRange n).flatMap fun i => c.bits (f i)
  run w := step (c.readN n w) fun xs r =>
    if h : xs.length = n then success (pack xs h) r else reject
  bounded w := by
    apply compose (c.readN_bound n w)
    intro xs r
    split
    · exact success_bound ..
    · exact reject_bound _
  exactRead w f r := by
    rw [erase, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨xs,u⟩,hx,he⟩
      obtain ⟨len,hw⟩ := (c.readN_iff ..).mp hx
      simp only [dif_pos len, success, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl⟩
      rw [hw]
      simpa only [List.flatMap_map] using congrArg (fun ys => ys.flatMap c.bits ++ u) (map_pack xs len).symm
    · intro h
      refine ⟨((List.finRange n).map f,r), (c.readN_iff ..).mpr ⟨by simp, ?_⟩, ?_⟩
      · simpa only [List.flatMap_map] using h
      · simp [success, pack_map]

/-- Re-expose a field through mutually inverse data layouts. -/
def iso {β : Type} (out : β → α) (back : α → β)
    (left : ∀ b, back (out b) = b) (right : ∀ a, out (back a) = a) : Field β where
  bits b := c.bits (out b)
  run w := step (c.run w) (fun a => success (back a))
  bounded w := compose (c.bounded w) (fun _ _ => success_bound ..)
  exactRead w b r := by
    rw [erase, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨a,u⟩,ha,h⟩
      cases h
      rw [right]
      exact (c.exactRead ..).mp ha
    · rintro rfl
      exact ⟨(_, _), c.roundTrip .., by simp [success, left]⟩

def pair {β : Type} (d : Field β) : Field (α × β) where
  bits x := c.bits x.1 ++ d.bits x.2
  run w := step (c.run w) fun a t => step (d.run t) fun b => success (a,b)
  bounded w := compose (c.bounded w) fun _ t => compose (d.bounded t) fun _ _ => success_bound ..
  exactRead w x r := by
    obtain ⟨a,b⟩ := x
    simp only [erase, Option.bind_eq_some_iff, success, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u,t⟩,hu,⟨v,z⟩,hv,⟨rfl,rfl⟩,rfl⟩
      dsimp only at hv ⊢
      rw [(c.exactRead ..).mp hu, (d.exactRead ..).mp hv, List.append_assoc]
    · rintro rfl
      rw [List.append_assoc]
      exact ⟨(_,_), c.roundTrip .., (_,_), d.roundTrip .., ⟨rfl,rfl⟩,rfl⟩

end Field
end ATL.Encoding.Listed
