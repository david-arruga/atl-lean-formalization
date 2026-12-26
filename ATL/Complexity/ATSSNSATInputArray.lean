import ATL.Complexity.ATSSNSATInputField

/-! Exact-size directories of fields. Read consecutive prefixes,
then materialize one array per successful directory. The table
lookup returned by a directory performs a single indexed read. -/
namespace ATL.Complexity.ATSSNSAT.Input.Reader
open Encoding Guarded
variable {α : Type} (c : Reader α)

/-- Charge two operations for the empty list and at most eight
operations per element in addition to the subreader. -/
def takeN : Nat → Word → Bill (Option (List α × Word))
  | 0, w => ⟨some ([],w),2⟩
  | k+1, w =>
    let a := c.run w
    match a.out with
    | none => ⟨none,a.cost+4⟩
    | some (x,t) =>
      let r := takeN k t
      ⟨r.out.map (fun p => (x::p.1,p.2)),a.cost+r.cost+8⟩

theorem takeN_iff (k : Nat) (w : Word) (xs : List α) (r : Word) :
    (takeN c k w).out = some (xs,r) ↔ xs.length = k ∧ w = xs.flatMap c.bits ++ r := by
  induction k generalizing w xs with
  | zero => cases xs <;> simp [takeN]
  | succ k ih =>
    constructor
    · simp only [takeN]
      split
      · simp
      · rename_i x t e
        intro h
        obtain ⟨⟨ys,u⟩,ok,pair⟩ := Option.map_eq_some_iff.mp h
        cases pair
        obtain ⟨len,eq⟩ := (ih _ _).mp ok
        rw [(c.exactRead ..).mp e,eq,List.flatMap_cons,List.append_assoc,List.length_cons,len]
        exact ⟨rfl,rfl⟩
    · cases xs with
      | nil => simp
      | cons x ys =>
        rintro ⟨len,rfl⟩
        have h := (c.exactRead _ x (ys.flatMap c.bits ++ r)).mpr rfl
        have e := (ih _ ys).mpr ⟨Nat.succ.inj len,rfl⟩
        simp only [List.flatMap_cons,List.append_assoc,takeN,h,e,Option.map_some]

theorem takeN_cost (k : Nat) (w : Word) :
    (takeN c k w).cost ≤ k*(c.fee+8)+2 := by
  induction k generalizing w with
  | zero => simp [takeN]
  | succ k ih =>
    have h := c.bounded w
    rw [takeN,Nat.succ_mul]
    split
    · dsimp only; omega
    · rename_i a t _
      have := ih t
      dsimp only
      omega

/-- Count a length scan, validation, the list-to-array pass and
packaging. Failed attempts may stop before that second traversal. -/
def fill (k : Nat) (w : Word) : Bill (Option ((Fin k → α) × Word)) :=
  let v := takeN c k w
  match v.out with
  | none => ⟨none,v.cost+2⟩
  | some (xs,t) =>
    let r := if h : xs.length = k then some (Listed.Field.pack xs h,t) else none
    ⟨r,v.cost+8*k+8⟩

theorem fill_iff (k : Nat) (w : Word) (f : Fin k → α) (r : Word) :
    (fill c k w).out = some (f,r) ↔
      w = (List.finRange k).flatMap (fun i => c.bits (f i)) ++ r := by
  constructor
  · simp only [fill]
    split
    · simp
    · rename_i xs t e
      split
      · rename_i h
        rintro u
        cases u
        have g := ((takeN_iff ..).mp e).2
        have eq := congrArg (fun ys => ys.flatMap c.bits ++ r) (Listed.Field.map_pack xs h)
        simpa only [List.flatMap_map] using g.trans eq.symm
      · simp
  · intro h
    have e : (takeN c k w).out = some ((List.finRange k).map f,r) :=
      (takeN_iff ..).mpr ⟨by simp,by simpa only [List.flatMap_map] using h⟩
    simp [fill,e,Listed.Field.pack_map]

def directory (k : Nat) : Reader (Fin k → α) where
  bits f := (List.finRange k).flatMap fun i => c.bits (f i)
  run := fill c k
  fee := k*(c.fee+16)+10
  exactRead := fill_iff c k
  bounded w := by
    have h := takeN_cost c k w
    rw [Nat.mul_add k] at h
    rw [Nat.mul_add k,fill]
    split <;> dsimp only <;> omega

end ATL.Complexity.ATSSNSAT.Input.Reader
