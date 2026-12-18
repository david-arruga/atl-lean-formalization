import ATL.Complexity.HardEmitTable

/-! The initial symbols arrive from one left-to-right pass with a final
blank. A second counter loop emits the default guard without reading bits. -/
namespace ATL.Complexity.HardEmitSeed
open HardPrefix HardLoop HardNames HardField Encoding ClaimGame
variable {σ : Type} {p n a : Nat} (emit : σ → Bool → σ)
open HardEmitField

def consume (run : Nat → Option Bool → σ → σ) : Word → Nat → σ → σ
  | [], j, z => run j none z
  | b::bs, j, z => consume run bs (j+1) (run j (some b) z)

theorem consume_eq (run : Nat → Option Bool → σ → σ) (w : Word) (j : Nat)
    (read : Nat → Option Bool) (ok : ∀ i, read (j+i) = w[i]?) (z : σ) :
    consume run w j z =
      (List.range' j (w.length+1)).foldl (fun s i => run i (read i) s) z := by
  induction w generalizing j z with
  | nil =>
    have h : read j = none := by simpa using ok 0
    simp [consume,List.range'_succ,h]
  | cons b bs ih =>
    have h : read j = some b := by simpa using ok 0
    rw [consume,List.length_cons,List.range'_succ,List.foldl_cons,h]
    apply ih
    intro i
    rw [show j+1+i = j+(i+1) by omega,ok,List.getElem?_cons_succ]

variable (M : Machine n a) (N : Names n a p) (d : Nat) (w : Word)

def entry (j : Nat) (b : Option Bool) : Cell n a :=
  ⟨match b with | none => .blank | some x => .input x,
    if j = 0 then some M.start else none⟩

def row (j : Nat) (b : Option Bool) :=
  arrow emit (matchBits emit N.place (d+2) j) (sym emit (N.cell (entry M j b)))

def rows (z : σ) :=
  truth emit (N.tag .center) (consume (fun i b => front emit (row emit M N d i b)) w 0 z)

def seed :=
  pair emit (rows emit M N d w)
    (arrow emit (inv emit (select emit (N.tag .center) (w.length+1)
      (matchBits emit N.place (d+2)))) (sym emit (N.cell ⟨.blank,none⟩)))

theorem entry_ok (j : Nat) : entry M j w[j]? = HardSeed.start M w j := by
  simp [entry,HardSeed.start,Machine.initial,Config.row,Machine.initialTape,show ¬ (j : Int) < 0 by omega]
  cases w[j]? <;> rfl

theorem rows_ok : Writes emit (rows emit M N d w)
    (HardLogic.every (N.tag .center) (List.range (w.length+1)) fun j =>
      HardLogic.imp (equals N.place (d+2) j) (.atom (N.cell (HardSeed.start M w j)))) := by
  have eq : rows emit M N d w = many emit (N.tag .center) (List.range (w.length+1))
      (fun j => row emit M N d j w[j]?) := by
    funext z
    unfold rows many
    rw [List.range_eq_range',consume_eq _ w 0 (fun j => w[j]?) (by simp)]
  rw [eq]
  apply allList
  intro j _
  unfold row
  rw [entry_ok]
  exact implies (match_ok emit _ _ _) (symbol emit _)

theorem seed_ok : Writes emit (seed emit M N d w) (HardSeed.seed M N d w) :=
  conjunction (rows_ok emit M N d w)
    (implies (negative (anyRange fun j _ => match_ok emit _ _ j)) (symbol emit _))

end ATL.Complexity.HardEmitSeed
