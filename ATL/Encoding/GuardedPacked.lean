import ATL.Encoding.GuardedKeyGame
import ATL.Encoding.GuardedExpand

/-! REP-005(1). Start from a packed list of destinations. The order
is fullProfiles, with the first player varying slowest. The source
contains no keys and no transition oracle. Charge for building the
profiles, exact lockstep pairing, all coordinate reads and the emitted
tree. An extra entry is as invalid as a missing entry. -/
namespace ATL.Encoding.Guarded.Packed
open Listed.Wire.Pull.Schedule FromExplicit
variable {k p q : Nat} {X Y : Type}

/-- Read the two list constructors together. On each matched pair
allow for both tests, the result inspection, a pair, a cons and a tag. -/
def pair : List X → List Y → Bill (Option (List (X × Y)))
  | [], [] => ⟨some [],3⟩
  | [], _ :: _ | _ :: _, [] => ⟨none,3⟩
  | x :: xs, y :: ys =>
    let t := pair xs ys
    ⟨t.out.map ((x,y) :: ·),t.cost+6⟩

theorem pair_spec (xs : List X) (ys : List Y) :
    (pair xs ys).out = (if xs.length = ys.length then some (xs.zip ys) else none) ∧
    (pair xs ys).cost ≤ 6*xs.length+3 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pair]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pair]
    | cons y ys =>
      have t := (ih ys).2
      simp only [pair,(ih ys).1,List.length_cons,Nat.succ.injEq]
      split <;> simp <;> omega

theorem zip_self (xs : List X) (f : X → Y) :
    xs.zip (xs.map f) = xs.map (fun x => (x,f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

def prepare (d : Menus k) (ts : List (Fin q)) :
    Bill (Option (List (Joint d × Fin q))) :=
  let g := generate d
  let t := pair g.1.1 ts
  ⟨t.out,(k+1)*(12*g.1.2 + 5*g.2 + 1)+t.cost⟩

theorem prepare_spec (d : Menus k) (ts : List (Fin q)) :
    (prepare d ts).out = if entries d = ts.length then some ((fullProfiles d).zip ts)
      else none := by
  simp only [prepare,ToExplicit.generate_out,(pair_spec ..).1,fullProfiles_length]

theorem reject (d : Menus k) (ts : List (Fin q)) :
    (prepare d ts).out = none ↔ entries d ≠ ts.length := by
  rw [prepare_spec]
  split <;> simp_all

theorem prepare_cost (d : Menus k) (ts : List (Fin q)) :
    (prepare d ts).cost ≤ (k+1)*(12*((k+1)*entries d)+5*k+1) + (6*entries d+3) := by
  have t := (pair_spec (generate d).1.1 ts).2
  rw [show (generate d).1.1.length = entries d by rw [ToExplicit.generate_out,fullProfiles_length]] at t
  have h := ToExplicit.generate_le d
  have e : (generate d).2 = k := by rw [generate_eq]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) t
  omega

structure Data (k p q : Nat) where
  labels : Vector Bool p
  menus : Menus k
  dest : List (Fin q)

def pack (r : GameRow k p q) : Data k p q :=
  ⟨r.labels,r.menus,(fullProfiles r.menus).map r.next⟩

theorem keys (r : GameRow k p q) :
    (prepare r.menus (pack r).dest).out = some (bindings r) := by
  simp only [pack,prepare_spec,List.length_map,fullProfiles_length,if_true,
    zip_self,bindings]

/-- Row and field access, result test, output record and tag.
A spine lookup for a generated coordinate has at most k steps. -/
def convert (d : Data k p q) (fallback : Fin q) : Bill (Option (Row k p q)) :=
  let t := prepare d.menus d.dest
  match t.out with
  | none => ⟨none,t.cost + 6⟩
  | some xs =>
    let u := compile fallback xs
    ⟨some ⟨d.labels,d.menus,u.out⟩,t.cost + (k+1)*u.cost + 6⟩

theorem no_truncation (d : Data k p q) (i : Fin q) :
    (convert d i).out = none ↔ entries d.menus ≠ d.dest.length := by
  unfold convert
  simp only [prepare_spec]
  split <;> simp_all

theorem recover (r : GameRow k p q) (i : Fin q) :
    (convert (pack r) i).out = some (row r i) := by
  have e : (prepare (pack r).menus (pack r).dest).out = some (bindings r) := keys r
  simp only [convert,e]
  rfl

theorem faithful (r : GameRow k p q) (i : Fin q) :
    (convert (pack r) i).out.map Row.expand = some r := by
  rw [recover,Option.map_some,expand]

def unitPrice (k : Nat) := (k+1)*(12*(k+1)+5*k+1+(5*k+6)+3) + 15

theorem cost (d : Data k p q) (i : Fin q) :
    (convert d i).cost ≤ unitPrice k * (entries d.menus+1) := by
  let m := entries d.menus
  have a := prepare_cost d.menus d.dest
  have b : (convert d i).cost ≤
      (prepare d.menus d.dest).cost + (k+1)*((5*k+6)*m+3) + 6 := by
    unfold convert
    by_cases h : entries d.menus = d.dest.length
    · simp only [prepare_spec,if_pos h,(compile_count ..).2,List.length_zip,fullProfiles_length]
      rw [← h,Nat.min_self]
      exact Nat.le_refl _
    · simp only [prepare_spec,if_neg h]
      omega
  have h : (12*((k+1)*m) + 5*k + 1) + ((5*k+6)*m+3) ≤
      (12*(k+1)+5*k+1+(5*k+6)+3)*(m+1) := by
    rw [Nat.mul_succ]
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
    omega
  have u := Nat.mul_le_mul_left (k+1) h
  rw [Nat.mul_add,← Nat.mul_assoc (k+1) _ (m+1)] at u
  unfold unitPrice
  rw [Nat.add_mul]
  change _ ≤ (k+1)*(12*((k+1)*m)+5*k+1)+(6*m+3) at a
  change _ ≤ _ * (m+1) + 15*(m+1)
  omega

end ATL.Encoding.Guarded.Packed
