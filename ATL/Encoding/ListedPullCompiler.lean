import ATL.Encoding.ListedTokenPull
import ATL.Encoding.ListedSlotCount

namespace ATL.Encoding.Listed.Wire.Pull
open ScanCost

open GameCost

structure Report where
  result : Result
  previous : Meter
  bits : Nat
  slots : Nat
  deriving Repr, DecidableEq

def Report.total (r : Report) :=
  r.previous.total - r.previous.directories + r.bits + r.slots

def query (g : Frame) (u : Word) :=
  syntaxT g.players.val g.atoms.val (u.length / 3) 1 u

theorem query_ok (g : Frame) (u : Word) : Sound 0 u (formulaPass g u) (query g u) :=
  syntax_ok ..

def compile (w : Word) : Report :=
  let t := front w
  match t.out.1 with
  | none => ⟨.malformed,{ fields := t.out.2 },t.bits,t.slots⟩
  | some (g,u) =>
    let z := query g u
    let fields := t.out.2 + z.out.2
    let a := if answer z.out then process g u fields
      else (.malformed, { fields, suffixCells := u.length+1 })
    ⟨a.1,a.2,t.bits+z.bits,t.slots⟩

theorem compatible (w : Word) :
    ((compile w).result,(compile w).previous) = execute w := by
  unfold compile execute
  simp only [(front_ok w).erase,(query_ok _ _).erase]
  cases (frame.run w).1 with
  | none => rfl
  | some v => cases v; simp

theorem result_eq (w : Word) : (compile w).result = run w :=
  (congrArg Prod.fst (compatible w)).trans (erasure w)

theorem slots_eq (w : Word) : (compile w).slots = (front w).slots := by
  unfold compile
  dsimp only
  split <;> rfl

theorem bits_range (w : Word) :
    (front w).bits ≤ (compile w).bits ∧ (compile w).bits ≤ w.length := by
  have h := front_ok w
  unfold compile
  dsimp only
  split
  · exact ⟨Nat.le_refl _,h.reads⟩
  · rename_i g u e
    rw [h.erase] at e
    have := h.exactBits g u e
    have := (query_ok g u).reads
    dsimp only
    omega

theorem syntax_end (k p t m : Nat) (u : Word)
    (yes : answer (syntaxPass k p t m u) = true) :
    (syntaxPass k p t m u).1 = some (true,[]) := by
  induction t generalizing m u with
  | zero =>
    cases m <;> cases u <;> first | rfl | contradiction
  | succ t ih =>
    cases m with
    | zero => cases u <;> first | rfl | contradiction
    | succ m =>
      rw [syntaxPass] at yes ⊢
      cases h : TreeScan.token k p u with
      | none => rw [h] at yes; contradiction
      | some v =>
        obtain ⟨a,r⟩ := v
        rw [h] at yes
        exact ih (m+a) r yes

theorem query_all (g : Frame) (u : Word) (yes : answer (formulaPass g u) = true) :
    (query g u).bits = u.length :=
  (query_ok g u).exactBits true [] (syntax_end _ _ _ _ _ yes)

theorem bits_exact (x : Source) : (compile (encode x)).bits = (encode x).length := by
  let g := prefixOf x
  let v := putTree x.formula []
  have ok : (front (encode x)).out.1 = some (g,v) := by
    rw [(front_ok _).erase]; exact frame.roundTrip ..
  have yes := (syntax_iff g v).mpr ⟨x.formula,rfl⟩
  unfold compile
  simp only [ok,query_all g v yes]
  exact (front_ok _).exactBits g v (frame.roundTrip ..)

theorem slots_exact (g : Frame) (u : Word) :
    (compile (frame.bits g ++ u)).slots = g.states.val * (g.players.val+1) := by
  rw [slots_eq,discarded]

end ATL.Encoding.Listed.Wire.Pull
