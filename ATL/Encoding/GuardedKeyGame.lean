import ATL.Encoding.GuardedBatch
import ATL.Encoding.GuardedKeys

/-! LMO08 Theorem 4.2(1) on an entire keyed game. Every key supplies
all player coordinates. The translator receives their lists directly
and never queries a transition function. Labels and menus are shared.
A state serves as its own unconditional fallback. -/
namespace ATL.Encoding.Guarded.FromExplicit
variable {k p q : Nat}

structure Keyed (k p q : Nat) where
  labels : Vector Bool p
  menus : Menus k
  table : List (Joint menus × Fin q)

variable (x : Fin q → Keyed k p q)

/-- One indexed source row access, two shared field references and
one destination row in addition to the emitted program. -/
def produce (i : Fin q) : Bill (Row k p q) :=
  let r := x i
  let t := compile i r.table
  ⟨⟨r.labels,r.menus,t.out⟩,t.cost + 4⟩

def translate := batch (produce x)

def keyedWords (i : Fin q) := (k+1)*(x i).table.length

def mass := q + 1 + sum (keyedWords x)

theorem linear : (translate x).cost ≤ 14 * mass x := by
  have b : ∀ i, (produce x i).cost ≤ 6 * keyedWords x i + 10 := by
    intro i
    have := (compile_bounds i (x i).table).2
    unfold keyedWords produce
    dsimp only
    omega
  have t := sum_affine (fun i => (produce x i).cost) (keyedWords x) 6 10 b
  rw [translate,batch_cost,mass]
  omega

/-- Count a row record as well as the entire tree of each program. -/
theorem output_le :
    ((translate x).out.map fun r => r.program.size + 1).sum ≤ (translate x).cost := by
  have b : ∀ i, (produce x i).out.program.size + 1 ≤ 1 * (produce x i).cost + 0 := by
    intro i
    have := (compile_bounds i (x i).table).1
    simp only [produce,Nat.one_mul,Nat.add_zero]
    omega
  have t := sum_affine _ _ _ _ b
  simp only [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at t
  rw [translate,batch_cost,batch_out,List.map_map]
  exact Nat.le_trans t (by omega)

theorem length : (translate x).out.length = q := by
  rw [translate,batch_out,List.length_map,List.length_finRange]

/-- Row access is for interpreting the finished list. It contributes
no extra pass to the cost of producing that list. -/
def result (i : Fin q) : Row k p q :=
  (translate x).out[i.val]'(by rw [length]; exact i.isLt)

theorem result_eq (i : Fin q) : result x i = (produce x i).out := by
  have e := batch_get (produce x) i
  change (translate x).out[i.val]? = _ at e
  rw [List.getElem?_eq_getElem (by rw [length]; exact i.isLt)] at e
  exact Option.some.inj e

variable (f : (i : Fin q) → Joint (x i).menus → Fin q)

def source (i : Fin q) : GameRow k p q := ⟨(x i).labels,(x i).menus,f i⟩

def Valid := ∀ i, Complete (f i) (x i).table

theorem recover (h : Valid x f) (i : Fin q) :
    (result x i).expand = source x f i := by
  rw [result_eq]
  exact congrArg (GameRow.mk (x i).labels (x i).menus) (funext (complete_run (h i) i))

theorem correct (hk : 0 < k) (h : Valid x f) :
    (game hk (source x f)).toModel.AlternatingBisimulation
      (game hk fun i => (result x i).expand).toModel Eq ∧
    (∀ i : Fin q, ∃ j : Fin q, i = j) ∧ (∀ j : Fin q, ∃ i : Fin q, i = j) :=
  ⟨same hk (fun i => (recover x f h i).symm),fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩⟩

/-- Canonical keyed representation, used only to specify inputs. -/
def supplied (r : Fin q → GameRow k p q) (i : Fin q) : Keyed k p q :=
  ⟨(r i).labels,(r i).menus,bindings (r i)⟩

theorem supplied_mass (r : Fin q → GameRow k p q) :
    mass (supplied r) = q + 1 + sum (fun i => (k+1)*entries (r i).menus) := by
  unfold mass keyedWords supplied
  simp only [bindings_length]

theorem canonical (hk : 0 < k) (r : Fin q → GameRow k p q) :
    (game hk r).toModel.AlternatingBisimulation
      (game hk fun i => (result (supplied r) i).expand).toModel Eq ∧
    (translate (supplied r)).cost ≤ 14 * (q + 1 + sum (fun i => (k+1)*entries (r i).menus)) := by
  rw [← supplied_mass]
  exact ⟨(correct (supplied r) (fun i => (r i).next) hk (fun i => bindings_complete (r i))).1,
    linear _⟩

/-- A one-state game with one legal choice per player. -/
def dummy (k : Nat) : GameRow k 1 1 :=
  ⟨#v[false],fun _ => ⟨1,by decide⟩,fun _ => 0⟩

theorem dummy_entries (k : Nat) : entries (dummy k).menus = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [entries]
    change entries (dummy k).menus * 1 = 1
    rw [ih]

theorem dummy_size (k : Nat) :
    (result (supplied (fun _ => dummy k)) 0).program.size = 2*k+4 := by
  rw [result_eq]
  change (compile 0 (bindings (dummy k))).out.size = _
  rw [(compile_count ..).1,bindings_length,dummy_entries,Nat.mul_one]

/-- A limitation of this key-by-key translator only. No fixed bound on
the size of its programs follows from the bare entry count alone. -/
theorem dummy_unbounded (b : Nat) :
    ∃ k, 0 < k ∧ entries (dummy k).menus = 1 ∧
      b < (result (supplied (fun _ => dummy k)) 0).program.size := by
  refine ⟨b+1,Nat.succ_pos _,dummy_entries _,?_⟩
  rw [dummy_size]
  omega

end ATL.Encoding.Guarded.FromExplicit
