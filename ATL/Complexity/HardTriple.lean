import ATL.Complexity.HardNames

/-! A parent chooses a single producing triple before requesting
three tagged children. Each request uses only Boolean syntax and AX. -/
namespace ATL.Complexity.HardTriple
open HardNames HardLogic HardAddress ClaimGame

variable {n a p : Nat} (M : Machine n a) (N : Names n a p)

def child (t : Tag) (x : Cell n a) :=
  ex (both (.atom (N.tag t)) (.atom (N.cell x)))

def family (v : Triple n a) :=
  both (child N .left v.1) (both (child N .center v.2.1) (child N .right v.2.2))

def produces (x : Cell n a) :=
  anyOf (N.cell x) ((enumerate (triples n a)).filter fun v =>
    decide (M.localRule v.1 v.2.1 v.2.2 = x)) (family N)

def localCheck :=
  every (N.tag .center) (enumerate (cells n a)) fun x =>
    imp (.atom (N.cell x)) (produces M N x)

def oneHot :=
  anyOf (N.tag .center) (enumerate (cells n a)) fun x =>
    every (N.cell x) (enumerate (cells n a)) fun y =>
      HardField.literal (N.cell y) (decide (y = x))

variable {S : Type} (G : Graph S p) (s : S)

def Has (t : Tag) (x : Cell n a) :=
  ∃ u, G.edge s u ∧ G.label u (N.tag t) ∧ G.label u (N.cell x)

theorem one_iff : sat G s (oneHot N) ↔
    ∃ x, ∀ y, G.label s (N.cell y) ↔ y = x := by
  simp [oneHot,HardField.literal_iff]

theorem local_iff : sat G s (localCheck M N) ↔
    ∀ x, G.label s (N.cell x) → ∃ l c r, M.localRule l c r = x ∧
      Has N G s .left l ∧ Has N G s .center c ∧ Has N G s .right r := by
  simp [localCheck,produces,family,child,Has]

end ATL.Complexity.HardTriple
