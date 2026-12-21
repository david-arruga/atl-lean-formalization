import ATL.Encoding.SerialComparison

/-! A serial labelled graph for safety conditions on an AND/OR arena.
Both endpoints lie in the same graph. A choice offered on both sides
can be matched identically, even for the reverse obligation. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph

structure Arena (S : Type) (A : S → Type) where
  step : (s : S) → A s → S
  all : S → Bool
  bad : S → Bool
  choose : (s : S) → A s
  mark : (s : S) → A s → A s → Bool
  exactMark : ∀ s i j, mark s i j = true ↔ i = j

variable {S : Type} {A : S → Type}

inductive Vertex (A : S → Type) where
  | base (s : S) (right : Bool)
  | ask (s : S) (pick : Option (A s))
  | pin (s : S) (i : A s) (right : Bool)

variable (G : Arena S A)
open Vertex

def label : Vertex A → Bool × Option (Sigma A)
  | .base s b => (b && G.bad s,none)
  | .ask .. => (false,none)
  | .pin s i _ => (false,some ⟨s,i⟩)

def flag (s : S) : Option (A s) → A s → Bool
  | none,_ => false
  | some i,j => G.mark s i j

def edge : Vertex A → Vertex A → Prop
  | .base s b,v =>
    if G.all s then ∃ i, v = pin s i b
    else (b = false ∧ v = ask s none) ∨ ∃ i, v = ask s (some i)
  | .ask s c,v => ∃ j, v = pin s j (flag G s c j)
  | .pin s i b,v => v = base (G.step s i) b

theorem serial (x : Vertex A) : ∃ y, edge G x y := by
  cases x with
  | base s b =>
    by_cases h : G.all s
    · exact ⟨pin s (G.choose s) b,by rw [edge,if_pos h]; exact ⟨_,rfl⟩⟩
    · exact ⟨ask s (some (G.choose s)),by rw [edge,if_neg h]; exact .inr ⟨_,rfl⟩⟩
  | ask s c => exact ⟨_,G.choose s,rfl⟩
  | pin s i b => exact ⟨base (G.step s i) b,rfl⟩

abbrev Rel (A : S → Type) := Vertex A → Vertex A → Prop

def matchesStep (R : Rel A) (x y : Vertex A) :=
  ∀ u, edge G x u → ∃ v, edge G y v ∧ R u v

def valid (back : Bool) (R : Rel A) :=
  ∀ x y, R x y → label G x = label G y ∧ matchesStep G R x y ∧
    (back = true → matchesStep G (fun v u => R u v) y x)

def related (back : Bool) (s : S) :=
  ∃ R, valid G back R ∧ R (base s false) (base s true)

def closed (P : S → Prop) :=
  ∀ s, P s → G.bad s = false ∧
    (if G.all s then ∀ i, P (G.step s i) else ∃ i, P (G.step s i))

def safe (s : S) := ∃ P, closed G P ∧ P s

inductive Lift (P : S → Prop) : Rel A where
  | same (v) : Lift P v v
  | base (s) : P s → Lift P (.base s false) (.base s true)
  | ask (s) (i : A s) : P (G.step s i) → Lift P (.ask s none) (.ask s (some i))
  | pin (s) (i : A s) : P (G.step s i) → Lift P (.pin s i false) (.pin s i true)

end ATL.Encoding.Listed.Relation.ChoiceGraph
