import ATL.Encoding.GuardedLookup
import ATL.Encoding.GuardedRewrite
import ATL.Encoding.GuardedTranslation

/-! LMO08, Definitions 2.1–2.2. The source chooses natural move
names in finite, nonempty menus. The model uses actual names. Its
numbered implementation uses positions in each local menu. -/
namespace ATL.Encoding.Guarded.Sparse
open Compression
variable {k p q : Nat}

structure Named (k p q : Nat) where
  labels : Vector Bool p
  moves : Fin k → Menu
  program : Program k q

/-- State and player dependent legal values. The successor evaluates
the original ordered program directly on the selected numbers. -/
def model (rs : Fin q → Named k p q) : Model (Fin k) (Fin q) (Fin p) where
  Action s a := ((rs s).moves a).Action
  actionNonempty s a := ⟨((rs s).moves a).name ⟨0,((rs s).moves a).positive⟩⟩
  next s j := choose (fun a => (j a).val) (rs s).program.fallback (rs s).program.rules
  label s a := (rs s).labels[a.val] = true

variable (r : Named k p q)

def dims : Menus k := fun a => (r.moves a).count
def names (j : Joint (dims r)) : Fin k → Nat :=
  fun a => ((r.moves a).name (j a)).val

/-- One indexed menu access, result test, and up to two guard nodes. -/
def substitute (a : Fin k) (v : Nat) : Bill (Guard k) :=
  let t := lookup v (r.moves a).names
  let g := match t.out with
    | none => Guard.neg Guard.top
    | some i => Guard.atom a i
  ⟨g,t.cost+4⟩

theorem substitute_eval (j : Joint (dims r)) (a : Fin k) (v : Nat) :
    (substitute r a v).out.eval (values j) = true ↔ names r j a = v := by
  let xs := (r.moves a).names
  have b : (lookup v xs).out = some (j a).val ↔ names r j a = v := by
    rw [found v xs (r.moves a).unique,List.getElem?_eq_getElem (show (j a).val < xs.length from (j a).isLt)]
    rw [Option.some.injEq]; rfl
  rw [← b]
  simp only [substitute]
  unfold xs
  cases (lookup v (r.moves a).names).out with
  | none => simp [Guard.eval]
  | some i =>
    simp only [Guard.eval,beq_iff_eq,values,Option.some.injEq]
    exact eq_comm

theorem substitute_size (a : Fin k) (v : Nat) : (substitute r a v).out.size ≤ 2 := by
  simp only [substitute]
  split <;> simp [Guard.size]

theorem substitute_cost (a : Fin k) (v : Nat) :
    (substitute r a v).cost ≤ 5*(r.moves a).names.length+6 := by
  have := lookup_cost v (r.moves a).names
  simp only [substitute]
  omega

def numbered : Row k p q :=
  ⟨r.labels,dims r,(rewriteProgram (substitute r) r.program).out⟩

theorem run (j : Joint (dims r)) :
    (numbered r).program.run j = choose (names r j) r.program.fallback r.program.rules :=
  rewriteProgram_eval (substitute r) r.program (values j) (names r j) (substitute_eval r j)

theorem identity (hk : 0 < k) (rs : Fin q → Named k p q) :
    (model rs).AlternatingBisimulation
      (game hk (fun s => (numbered (rs s)).expand)).toModel Eq := by
  refine matching _ _ (fun s a i j => ((rs s).moves a).name j = i)
    (fun s a => Iff.rfl) (fun s a i => ((rs s).moves a).onto i)
    (fun _ _ j => ⟨_,rfl⟩) ?_
  intro s i j h
  have e : names (rs s) j = fun a => (i a).val := by
    funext a
    exact congrArg Subtype.val (h a)
  exact (run (rs s) j |>.trans
    (congrArg (fun v => choose v (rs s).program.fallback (rs s).program.rules) e)).symm

/-- Distinguish the printed guard measure from the size of the
listed representation used by the algorithm. -/
structure Source where
  players : Block.Positive
  atoms : Block.Positive
  states : Block.Positive
  start : Fin states.val
  rows : Fin states.val → Named players.val atoms.val states.val

def printed (x : Source) :=
  x.states.val + sum fun i => formulaSize (x.rows i).program

def population := sum fun a => (r.moves a).names.length

def rowSize := population r + formulaSize r.program

def units (x : Source) :=
  x.players.val + x.atoms.val + x.states.val + sum fun i => rowSize (x.rows i)

end ATL.Encoding.Guarded.Sparse
