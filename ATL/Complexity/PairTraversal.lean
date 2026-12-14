import ATL.Complexity.AddressBoundary

/-! Silent traversal of the time and address coordinates of claim rows. -/
namespace ATL.Complexity.PairTraversal
open Transducer Adjacent BinaryCounter RegisterMove RegisterBranch RegisterLoop
open ClaimInit ClaimGame.Stream AddressBoundary

def count (H : Nat) := (H+1) * Circular.width H
def coords (H q : Nat) := (q / Circular.width H, q % Circular.width H)

theorem width_pos (H : Nat) : 0 < Circular.width H := by unfold Circular.width; omega

theorem count_pos (H : Nat) : 0 < count H :=
  Nat.mul_pos (Nat.succ_pos _) (width_pos H)

theorem coords_index (H i j : Nat) (hj : j < Circular.width H) :
    coords H (Circular.width H * i + j) = (i,j) := by
  simp [coords,Nat.mul_add_div (width_pos H),Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]

theorem index_coords (H q : Nat) :
    Circular.width H * (coords H q).1 + (coords H q).2 = q :=
  Nat.div_add_mod q (Circular.width H)

theorem valid (H q : Nat) (lt : q < count H) :
    (coords H q).1 ≤ H ∧ (coords H q).2 < Circular.width H :=
  ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (width_pos H)).mpr lt),
    Nat.mod_lt _ (width_pos H)⟩

theorem terminal (H : Nat) : coords H (count H) = (H+1,0) := by
  rw [count,Nat.mul_comm,← Nat.add_zero (Circular.width H * (H+1))]
  exact coords_index _ _ _ (width_pos H)

/-- Each valid pair has a unique position before the excluded endpoint. -/
theorem exactly_once (H i j : Nat) (hi : i ≤ H) (hj : j < Circular.width H) :
    ∃ q, q < count H ∧ coords H q = (i,j) ∧ ∀ l, coords H l = (i,j) → l = q := by
  refine ⟨Circular.width H * i + j,?_,coords_index H i j hj,?_⟩
  · have le := Nat.mul_le_mul_right (Circular.width H) (Nat.succ_le_succ hi)
    rw [Nat.succ_mul,Nat.mul_comm i] at le
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) le
  · intro l eq
    rw [← index_coords H l,eq]

theorem step_coords (H q : Nat) (lt : q < count H) :
    let i := (coords H q).1
    let j := (coords H q).2
    coords H (q+1) = (nextTime H i j,nextAddress H j) ∧
      (j+1 = Circular.width H ∧ i = H ↔ q+1 = count H) := by
  intro i j
  have ht : i ≤ H := (valid H q lt).1
  have ha : j < Circular.width H := (valid H q lt).2
  have next : coords H (q+1) = (nextTime H i j,nextAddress H j) := by
    have eq := consecutive H i j
    rw [show Circular.width H*i+j = q from index_coords H q] at eq
    rw [← eq]
    apply coords_index
    unfold nextAddress
    split <;> first | exact width_pos H | omega
  refine ⟨next,?_⟩
  have iff : q+1 = count H ↔ coords H (q+1) = (H+1,0) := by
    constructor
    · intro e; rw [e,terminal]
    · intro e
      rw [← index_coords H (q+1),e]
      simp [count,Nat.mul_comm]
  rw [iff,next]
  unfold nextTime nextAddress
  split <;> simp_all

variable {c k n a : Nat} {w : List Bool} {t : Tape}

/-- A proof witness records the tape at each call boundary. The machine
itself only keeps the current registers. The endpoint makes no call. -/
structure Walk (c k : Nat) (w : List Bool) (start : Tape) (m : Nat)
    (path : Nat → Tape) : Prop where
  initial : path 0 = start
  state : ∀ q ≤ m, Ready c k w (path q)
    (coords (deadline k w.length) q).1 (coords (deadline k w.length) q).2
  step : ∀ q < m, Exec (0 : Position w) (offset c 0 w) (offset c 4 w) (nextPair k)
    (path q) (path (q+1)) (decide (q+1 = count (deadline k w.length)))

theorem prefix_walk (s : Ready c k w t 0 0)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (m : Nat) (le : m ≤ count (deadline k w.length)) :
    ∃ path, Walk c k w t m path := by
  induction m with
  | zero =>
    refine ⟨fun _ => t,rfl,?_,fun q h => by omega⟩
    intro q h
    rw [show q = 0 by omega]
    simpa [coords] using s
  | succ m ih =>
    obtain ⟨path,old⟩ := ih (by omega)
    obtain ⟨ht,ha⟩ := valid _ m le
    obtain ⟨u,run,ready⟩ := next_pair 0 (old.state m (Nat.le_refl _)) cap ht ha
    obtain ⟨eq,stop⟩ := step_coords _ m le
    simp only [stop] at run
    refine ⟨fun q => if q = m+1 then u else path q,by simp [old.initial],?_,?_⟩
    · intro q h
      by_cases last : q = m+1
      · subst q; rw [if_pos rfl,eq]; exact ready
      · rw [if_neg last]; exact old.state q (by omega)
    · intro q h
      rw [if_neg (by omega : q ≠ m+1)]
      by_cases last : q = m
      · subst q; rw [if_pos rfl]; exact run
      · rw [if_neg (by omega : q+1 ≠ m+1)]; exact old.step q (by omega)

variable {path : Nat → Tape}

theorem Walk.trace (walk : Walk c k w t (count (deadline k w.length)) path) :
    let N := count (deadline k w.length)
    Trace (0 : Position w) (offset c 0 w) (offset c 4 w) (nextPair k) t N (path N) := by
  intro N
  suffices suffix : ∀ r q : Nat, q+(r+1) = N →
      Trace (0 : Position w) (offset c 0 w) (offset c 4 w) (nextPair k)
        (path q) (r+1) (path N) by
    have pos : 0 < N := count_pos _
    have h := suffix (N-1) 0 (by omega)
    rwa [walk.initial,Nat.sub_add_cancel pos] at h
  intro r
  induction r with
  | zero =>
    intro q eq
    have h := walk.step q (show q < N by omega)
    rw [eq] at h
    simp only [show count (deadline k w.length) = N from rfl,decide_true] at h
    exact .last h
  | succ r ih =>
    intro q eq
    have h := walk.step q (show q < N by omega)
    have ne : q+1 ≠ count (deadline k w.length) := show q+1 ≠ N by omega
    rw [decide_eq_false ne] at h
    exact .more h (ih (q+1) (by omega))

theorem Walk.final (walk : Walk c k w t (count (deadline k w.length)) path) :
    Ready c k w (path (count (deadline k w.length))) (deadline k w.length+1) 0 := by
  have h := walk.state _ (Nat.le_refl _)
  rw [terminal] at h
  exact h

private theorem body_unique {xs ys : List Bool} {p : Nat} {u : Tape}
    (eq : body p xs t = body p ys u) : xs = ys := by
  induction xs generalizing p ys t u with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have h := congrFun eq p
      rw [body,body,outside _ _ _ _ (.inl (Nat.lt_succ_self _))] at h
      simp [put] at h
  | cons b bs ih =>
    cases ys with
    | nil =>
      have h := congrFun eq p
      rw [body,body,outside _ _ _ _ (.inl (Nat.lt_succ_self _))] at h
      simp [put] at h
    | cons d ds =>
      rw [body,body] at eq
      have h := congrFun eq p
      rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _)),
        outside _ _ _ _ (.inl (Nat.lt_succ_self _))] at h
      simp [put] at h
      rw [h,ih eq]

theorem stored_unique {xs ys : List Bool} {p : Nat}
    (x : Stores t p xs) (y : Stores t p ys) : xs = ys :=
  body_unique (x.trans y.symm)

theorem ready_unique {i j l m : Nat} (x : Ready c k w t i j)
    (y : Ready c k w t l m) : (i,j) = (l,m) := by
  obtain ⟨_,_,a,ha⟩ := x.counters.timeData
  obtain ⟨_,_,b,hb⟩ := y.counters.timeData
  obtain ⟨_,_,d,hd⟩ := x.counters.addressData
  obtain ⟨_,_,e,he⟩ := y.counters.addressData
  rw [← ha,← hb,← hd,← he,stored_unique a b,stored_unique d e]

/-- Uniqueness concerns the actual counter contents at body entry. -/
theorem Walk.visits (walk : Walk c k w t (count (deadline k w.length)) path)
    (i j : Nat) (hi : i ≤ deadline k w.length) (hj : j < Circular.width (deadline k w.length)) :
    let N := count (deadline k w.length)
    ∃ q, q < N ∧ Ready c k w (path q) i j ∧
      ∀ l < N, Ready c k w (path l) i j → l = q := by
  obtain ⟨q,lt,eq,unique⟩ := exactly_once _ _ _ hi hj
  have state := walk.state q (Nat.le_of_lt lt)
  rw [eq] at state
  exact ⟨q,lt,state,fun l hl h => unique l (ready_unique (walk.state l (Nat.le_of_lt hl)) h)⟩

def loop (k : Nat) := untilTrue (nextPair k)
def machine (c k : Nat) := (ClaimInit.machine c k).chain (loop k).runOn

/-- Starting with blank tape, traverse all pairs and halt at the excluded
endpoint. This silent loop does not emit any rows. -/
theorem complete (n a k : Nat) :
    ∃ c : Nat, ∀ w : List Bool,
      let M := ClaimInit.machine c k
      let L := machine c k
      let H := deadline k w.length
      ceiling n a H < 2^widthAt c w ∧
      ∃ b d path, M.FirstHalt w b ∧ Walk c k w (M.run w b).tape (count H) path ∧
        L.FirstHalt w d ∧ (L.run w d).input = 0 ∧ (L.run w d).head = offset c 4 w ∧
        (L.run w d).tape = path (count H) ∧ Ready c k w (L.run w d).tape (H+1) 0 ∧
        L.output w d = [] ∧ L.space w d = M.space w b ∧
        L.space w d ≤ (4+5*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := first_claim n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,b,hb,input,head,s,out,bound⟩ := all w
  obtain ⟨p,walk⟩ := prefix_walk s cap _ (Nat.le_refl _)
  obtain ⟨d,hd,eq,o,space⟩ := walk.trace.execution.chain_run hb input head rfl
  refine ⟨cap,b,d,p,hb,walk,hd,?_,?_,?_,?_,o.trans out,space,Nat.le_trans (Nat.le_of_eq space) bound⟩
  all_goals unfold machine loop; rw [eq]
  · rfl
  · rfl
  · rfl
  · exact walk.final

end ATL.Complexity.PairTraversal
