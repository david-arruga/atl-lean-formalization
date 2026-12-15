import ATL.Encoding.RowScan

/-! A flat syntax validator. The pending count is the number of ordered
trees needed to complete the prefix. Only the proof reconstructs them. -/
namespace ATL.Encoding.TreeScan

variable {k p n d fuel : Nat} {w r : Word}

inductive Forest (k p : Nat) : Nat → Word → Prop
  | nil : Forest k p 0 []
  | cons {n : Nat} {w : Word} (f : InputFormula k p) (tail : Forest k p n w) :
      Forest k p (n+1) (putTree f w)

def token (k p : Nat) : Word → Option (Nat × Word)
  | false :: false :: false :: xs => (readIndex p xs).map fun a => (0,a.2)
  | false :: false :: true :: xs => some (1,xs)
  | false :: true :: false :: xs => some (2,xs)
  | false :: true :: true :: xs | true :: false :: false :: xs =>
    (RowScan.mask k xs).map fun r => (1,r)
  | true :: false :: true :: xs => (RowScan.mask k xs).map fun r => (2,r)
  | _ => none

inductive Field (k p : Nat) : Word → Nat → Word → Prop
  | atom (a : Fin p) (t : Word) :
      Field k p (false :: false :: false :: putIndex a t) 0 t
  | neg (t : Word) : Field k p (false :: false :: true :: t) 1 t
  | disj (t : Word) : Field k p (false :: true :: false :: t) 2 t
  | next (v : Vector Bool k) (t : Word) :
      Field k p (false :: true :: true :: (v.toList ++ t)) 1 t
  | always (v : Vector Bool k) (t : Word) :
      Field k p (true :: false :: false :: (v.toList ++ t)) 1 t
  | until (v : Vector Bool k) (t : Word) :
      Field k p (true :: false :: true :: (v.toList ++ t)) 2 t

theorem fields (h : token k p w = some (d,r)) : Field k p w d r := by
  unfold token at h
  split at h
  · obtain ⟨⟨a,t⟩,ha,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    rw [(readIndex_iff ..).mp ha]
    exact .atom a t
  · cases h; exact .neg _
  · cases h; exact .disj _
  · obtain ⟨t,ht,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨v,rfl⟩ := (RowScan.mask_iff ..).mp ht
    exact .next v _
  · obtain ⟨t,ht,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨v,rfl⟩ := (RowScan.mask_iff ..).mp ht
    exact .always v _
  · obtain ⟨t,ht,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨v,rfl⟩ := (RowScan.mask_iff ..).mp ht
    exact .until v _
  · contradiction

theorem progress (h : token k p w = some (d,r)) :
    r.length + 3 ≤ w.length ∧ d ≤ 2 := by
  cases fields h <;> simp only [List.length_cons,List.length_append,putIndex_length] <;> omega

theorem prepend (h : token k p w = some (d,r)) (tail : Forest k p (n+d) r) :
    Forest k p (n+1) w := by
  cases fields h with
  | atom a t => exact .cons (.atom a) tail
  | neg t => cases tail with | cons f fs => exact .cons (.neg f) fs
  | disj t =>
    cases tail with | cons f fs =>
      cases fs with | cons g gs => exact .cons (.disj f g) gs
  | next v t => cases tail with | cons f fs => exact .cons (.next v f) fs
  | always v t => cases tail with | cons f fs => exact .cons (.always v f) fs
  | «until» v t =>
    cases tail with | cons f fs =>
      cases fs with | cons g gs => exact .cons (.until v f g) gs

theorem peel (h : Forest k p (n+1) w) :
    ∃ d r, token k p w = some (d,r) ∧ Forest k p (n+d) r := by
  cases h with
  | cons f tail =>
    cases f with
    | atom a => exact ⟨0,_,by simp [putTree,token,readIndex_putIndex],tail⟩
    | neg f => exact ⟨1,_,rfl,.cons f tail⟩
    | disj f g => exact ⟨2,_,rfl,.cons f (.cons g tail)⟩
    | next v f => exact ⟨1,_,by simp [putTree,token,RowScan.mask],.cons f tail⟩
    | always v f => exact ⟨1,_,by simp [putTree,token,RowScan.mask],.cons f tail⟩
    | «until» v f g => exact ⟨2,_,by simp [putTree,token,RowScan.mask],.cons f (.cons g tail)⟩

def run (k p : Nat) : Nat → Nat → Word → Bool
  | _, 0, xs => xs.isEmpty
  | 0, _+1, _ => false
  | t+1, m+1, xs =>
    match token k p xs with
    | none => false
    | some (a,u) => run k p t (m+a) u

/-- Each successful field decreases the combined size of suffix and pending
counter, even in a prefix which will ultimately be rejected. -/
theorem decreases (h : token k p w = some (d,r)) (m : Nat) :
    (m+d) + r.length + 2 ≤ (m+1) + w.length := by
  obtain ⟨len,arity⟩ := progress h
  omega

theorem correct (enough : w.length < 3*(fuel+1)) :
    run k p fuel n w = true ↔ Forest k p n w := by
  induction fuel generalizing w n with
  | zero =>
    cases n with
    | zero =>
      rw [run,List.isEmpty_iff]
      exact ⟨fun h => h.symm ▸ Forest.nil,fun h => by cases h; rfl⟩
    | succ n =>
      constructor
      · simp [run]
      · intro f
        obtain ⟨a,u,h,_⟩ := peel f
        have := (progress h).1
        omega
  | succ t ih =>
    cases n with
    | zero =>
      rw [run,List.isEmpty_iff]
      exact ⟨fun h => h.symm ▸ Forest.nil,fun h => by cases h; rfl⟩
    | succ m =>
      rw [run]
      constructor
      · split
        · simp
        · rename_i d r h
          have := (progress h).1
          exact fun ok => prepend h ((ih (by omega : r.length < 3*(t+1))).mp ok)
      · intro f
        obtain ⟨a,u,h,tail⟩ := peel f
        rw [h]
        have := (progress h).1
        exact (ih (by omega : u.length < 3*(t+1))).mpr tail

def valid (k p : Nat) (w : Word) := run k p (w.length / 3) 1 w

theorem valid_iff (k p : Nat) (w : Word) :
    valid k p w = true ↔ ∃ f : InputFormula k p, w = putTree f [] := by
  rw [valid,correct (by omega)]
  constructor
  · intro h
    cases h with
    | cons f tail => cases tail; exact ⟨f,rfl⟩
  · rintro ⟨f,rfl⟩
    exact .cons f .nil

end ATL.Encoding.TreeScan
