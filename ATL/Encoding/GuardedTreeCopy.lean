import ATL.Encoding.GuardedGenerate

/-! REP-005(1). Copy every guard occurrence while consuming
destinations. An early or late end rejects the entire row.
The bound counts both list matches, pairing and output tags
as well as tree construction. -/
namespace ATL.Encoding.Guarded.Active
variable {k q : Nat}

def copy : Guard k → Bill (Guard k)
  | .top => ⟨.top,3⟩
  | .atom a v => ⟨.atom a v,3⟩
  | .neg g =>
    let t := copy g
    ⟨.neg t.out,t.cost+3⟩
  | .conj g h =>
    let t := copy g
    let u := copy h
    ⟨.conj t.out u.out,t.cost+u.cost+3⟩
  | .disj g h =>
    let t := copy g
    let u := copy h
    ⟨.disj t.out u.out,t.cost+u.cost+3⟩

theorem copy_spec (g : Guard k) :
    (copy g).out = g ∧ (copy g).cost = 3*g.size := by
  induction g <;> simp_all [copy,Guard.size,Nat.mul_add,Nat.add_assoc]

def write : List (Guard k) → List (Fin q) → Bill (Option (Rules k q))
  | [],[] => ⟨some [],3⟩
  | [],_::_ | _::_,[] => ⟨none,3⟩
  | g :: gs,t :: ts =>
    let a := copy g
    let b := write gs ts
    ⟨b.out.map ((a.out,t) :: ·),a.cost+b.cost+6⟩

theorem write_out (gs : List (Guard k)) (ts : List (Fin q)) :
    (write gs ts).out = if gs.length = ts.length then some (gs.zip ts) else none := by
  induction gs generalizing ts with
  | nil => cases ts <;> rfl
  | cons g gs ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [write,(copy_spec g).1,ih,List.length_cons,Nat.succ.injEq]
      split <;> rfl

theorem write_cost (gs : List (Guard k)) (ts : List (Fin q)) (s : Nat)
    (h : ∀ g ∈ gs, g.size = s) :
    (write gs ts).cost ≤ (3*s+6)*gs.length + 3 := by
  induction gs generalizing ts with
  | nil => cases ts <;> simp [write]
  | cons g gs ih =>
    cases ts with
    | nil => simp [write]
    | cons t ts =>
      have u := ih ts (fun a m => h a (.tail _ m))
      simp only [write,(copy_spec g).2,h g (.head _),List.length_cons,Nat.mul_succ]
      omega

def emit (d : Menus k) (ts : List (Fin q)) : Bill (Option (Rules k q)) :=
  let t := generate d k (Nat.le_refl _)
  let r := write t.out ts
  ⟨r.out,t.cost+r.cost⟩

theorem emit_out (d : Menus k) (ts : List (Fin q)) :
    (emit d ts).out = if entries d = ts.length then some ((keys d id).zip ts) else none := by
  simp only [emit,write_out,(generation d).1,keys_len]

theorem emit_cost (d : Menus k) (ts : List (Fin q)) :
    (emit d ts).cost ≤ 9*k+(6*count d+33)*entries d+3 := by
  have t := (generation d).2
  have w := write_cost (keys d id) ts (2*count d+1) (by
    intro g m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact size _ _ _)
  rw [keys_len] at w
  simp only [emit,(generation d).1,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at w ⊢
  omega

end ATL.Encoding.Guarded.Active
