import ATL.Satisfiability.Input

namespace ATL

/-- Finite data for a pointed CGS. Menu entries store the number of actions minus one.
Each transition row lists joint move vectors and their successors. -/
structure Candidate (k q p : Nat) where
  players_pos : 0 < k
  root : Fin q
  labels : Vector (Vector Bool p) q
  menus : Vector (Vector Nat k) q
  rows : Vector (List (Vector Nat k × Fin q)) q

namespace Candidate
variable {k q p : Nat}

private def lookup (key : Vector Nat k) (fallback : Fin q) :
    List (Vector Nat k × Fin q) → Fin q
  | [] => fallback
  | (x,t) :: rest => if x = key then t else lookup key fallback rest

private def key {d : Fin k → Nat} (j : (a : Fin k) → Fin (d a)) : Vector Nat k :=
  Vector.ofFn fun a => (j a).val

/-- The first matching entry wins. An omitted joint move loops at its source.
These conventions give every candidate a total deterministic transition. -/
def game (c : Candidate k q p) : FiniteCGS k q p where
  players_pos := c.players_pos
  label s a := c.labels[s.val][a.val] = true
  moveCount s a := c.menus[s.val][a.val] + 1
  moves_pos _ _ := Nat.zero_lt_succ _
  transition s j := lookup (key j) s c.rows[s.val]

def accepts (c : Candidate k q p) (f : InputFormula k p) : Bool :=
  f.check c.game (fun s a => inferInstanceAs (Decidable (c.labels[s.val][a.val] = true))) c.root

theorem accepts_iff (c : Candidate k q p) (f : InputFormula k p) :
    c.accepts f = true ↔ c.game.toModel.Satisfies f.decode c.root :=
  f.check_correct c.game _ c.root

private theorem lookup_map {d : Fin k → Nat} (tr : ((a : Fin k) → Fin (d a)) → Fin q)
    (s : Fin q) (j : (a : Fin k) → Fin (d a)) (xs : List ((a : Fin k) → Fin (d a)))
    (mem : j ∈ xs) :
    lookup (key j) s (xs.map fun h => (key h, tr h)) = tr j := by
  induction xs with
  | nil => simp at mem
  | cons h xs ih =>
    by_cases e : key h = key j
    · have eq : h = j := by
        funext a
        apply Fin.ext
        simpa [key] using congrArg (fun v : Vector Nat k => v[a.val]) e
      simp [lookup, eq]
    · have ne : j ≠ h := fun eq => e (eq ▸ rfl)
      simp [lookup, e, ih ((List.mem_cons.mp mem).resolve_left ne)]

/-- Tabulate every finite model, preserving its original state and action indices. -/
theorem represents (S : FiniteCGS k q p) (s : Fin q) :
    ∃ c : Candidate k q p, c.game = S ∧ c.root = s := by
  classical
  obtain ⟨hp, label, count, pos, tr⟩ := S
  obtain ⟨menus, rfl⟩ : ∃ v : Vector (Vector Nat k) q,
      (fun (t : Fin q) (a : Fin k) => v[t.val][a.val] + 1) = count := by
    refine ⟨Vector.ofFn (fun t => Vector.ofFn fun a => count t a - 1), ?_⟩
    funext t a
    simp
    have := pos t a
    omega
  obtain ⟨labels, rfl⟩ : ∃ v : Vector (Vector Bool p) q,
      (fun (t : Fin q) (a : Fin p) => v[t.val][a.val] = true) = label := by
    refine ⟨Vector.ofFn (fun t => Vector.ofFn fun a => decide (label t a)), ?_⟩
    funext t a
    simp
  let S : FiniteCGS k q p := ⟨hp, fun t a => labels[t.val][a.val] = true, _, pos, tr⟩
  let rows := Vector.ofFn fun t => (S.jointProfiles t).map fun j => (key j, tr t j)
  refine ⟨⟨hp, s, labels, menus, rows⟩, ?_, rfl⟩
  suffices eq : (fun t j => lookup (key j) t rows[t.val]) = tr by
    exact congrArg (fun transition => FiniteCGS.mk hp (fun t a => labels[t.val][a.val] = true) _ pos transition) eq
  funext t j
  simpa only [rows, Vector.getElem_ofFn] using
    lookup_map (tr t) t j (S.jointProfiles t) (S.mem_jointProfiles t j)

/-- An explicit finite witness exists exactly for finitely satisfiable inputs. -/
theorem finiteSatisfiable_iff (f : InputFormula k p) :
    FiniteSatisfiable f.decode ↔ ∃ q, ∃ c : Candidate k q p, c.accepts f = true := by
  constructor
  · rintro ⟨q, S, s, h⟩
    obtain ⟨c, rfl, rfl⟩ := represents S s
    exact ⟨q, c, (accepts_iff c f).mpr h⟩
  · rintro ⟨q, c, h⟩
    exact ⟨q, c.game, c.root, (accepts_iff c f).mp h⟩

end Candidate
end ATL
