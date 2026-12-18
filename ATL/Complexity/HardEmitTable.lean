import ATL.Complexity.HardEmitStep

/-! All lists in the transition and acceptance clauses depend only on
the fixed machine. No time, address or formula tree is enumerated here. -/
namespace ATL.Complexity.HardEmitTable
open HardPrefix HardLoop HardNames HardField Encoding ClaimGame
variable {σ : Type} {p n a : Nat} (emit : σ → Bool → σ)
open HardEmitField HardTriple
variable (M : Machine n a) (N : Names n a p)

def request (t : Branch) (x : Cell n a) :=
  someNext emit (pair emit (sym emit (N.tag t)) (sym emit (N.cell x)))

def group (v : Triple n a) :=
  pair emit (request emit N .left v.1)
    (pair emit (request emit N .center v.2.1) (request emit N .right v.2.2))

def table :=
  many emit (N.tag .center) (enumerate (cells n a)) fun x =>
    arrow emit (sym emit (N.cell x))
      (pick emit (N.cell x) ((enumerate (triples n a)).filter fun v =>
        decide (M.localRule v.1 v.2.1 v.2.2 = x)) (group emit N))

def unique :=
  pick emit (N.tag .center) (enumerate (cells n a)) fun x =>
    many emit (N.cell x) (enumerate (cells n a)) fun y =>
      lit emit (N.cell y) (decide (y = x))

def accept :=
  pick emit (N.tag .center) (enumerate (symbols a)) fun b =>
    pick emit (N.tag .center) ((List.finRange n).filter fun q => M.answer q == some true)
      fun q => sym emit (N.cell ⟨b,some q⟩)

theorem request_ok (t : Branch) (x : Cell n a) :
    Writes emit (request emit N t x) (child N t x) :=
  existsNext (conjunction (symbol emit _) (symbol emit _))

theorem group_ok (v : Triple n a) : Writes emit (group emit N v) (family N v) :=
  conjunction (request_ok emit N _ _)
    (conjunction (request_ok emit N _ _) (request_ok emit N _ _))

theorem table_ok : Writes emit (table emit M N) (localCheck M N) :=
  allList fun _ _ => implies (symbol emit _) (anyList fun v _ => group_ok emit N v)

theorem unique_ok : Writes emit (unique emit N) (oneHot N) :=
  anyList fun _ _ => allList fun _ _ => literal_ok emit _ _

theorem accept_ok : Writes emit (accept emit M N) (HardRules.accepting M N) :=
  anyList fun _ _ => anyList fun _ _ => symbol emit _

end ATL.Complexity.HardEmitTable
