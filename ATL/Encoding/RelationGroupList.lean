import ATL.Encoding.RelationGrouping
import ATL.Encoding.RelationNumbers

namespace ATL.Encoding.Listed.Relation.VM.Group
open Forward Wire.Pull.Path RelationCheck

abbrev Line := Spine × Nat

def key : Word → Spine → Bool
  | [],[] => true
  | b::m,a::x => (b || a == 0) && key m x
  | _,_ => false

def hit : Word → Spine → Spine → Bool
  | [],[],[] => true
  | b::m,a::x,c::y => (!b || c == a) && hit m x y
  | _,_,_ => false

def replies (m : Word) (x : Spine) (l : List Line) :=
  (l.filter (fun y => hit m x y.1)).map Prod.snd

def groups (m : Word) (l : List Line) :=
  (l.filter fun x => key m x.1).map fun x => replies m x.1 l

variable {k q p : Nat}

def mask (m : Fin k → Bool) := (List.finRange k).map m
def coords {d : Fin k → Nat} (x : Move d) := (List.finRange k).map fun i => (x i).val

theorem key_eq {d : Fin k → Nat} (m : Fin k → Bool) (x : Move d) :
    key (mask m) (coords x) = leader m x := by
  unfold mask coords leader check
  induction List.finRange k with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,key,ih,List.all_cons]

theorem hit_eq {d : Fin k → Nat} (m : Fin k → Bool) (x y : Move d) :
    hit (mask m) (coords x) (coords y) = agrees m x y := by
  unfold mask coords agrees check
  induction List.finRange k with
  | nil => rfl
  | cons i l ih =>
    have a : ((y i).val == (x i).val) = (y i == x i) :=
      Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
    simp only [List.map_cons,hit,a,ih,List.all_cons]

def records (d : Fin k → Nat) (f : Move d → Fin q) : List Line :=
  (canonical d).map fun x => (coords x,(f x).val)

theorem erase (d : Fin k → Nat) (m : Fin k → Bool) (f : Move d → Fin q) :
    groups (mask m) (records d f) = (collect d m f).map (List.map Fin.val) := by
  simp only [records,groups,replies,collect,List.filter_map,Function.comp_def,key_eq,
    hit_eq,List.map_map]

def lines (r : GameRow k p q) :=
  records (fun i => (r.menus i).val) r.next

def actions (l : List Line) := Layer.stream (l.map fun x => ActionBits.pack x.1)
def destinations (l : List Line) := l.flatMap fun x => putHeader x.2 []

theorem generated (r : GameRow k p q) :
    actions (lines r) = Layer.stream (ActionBits.store r.menus) := by
  simp only [actions,lines,records,ActionBits.store,Wire.Pull.Path.order,List.map_map]
  rfl

theorem paired (r : GameRow k p q) :
    destinations (lines r) = Numeral.unary (Numeral.targets r) := by
  simp only [destinations,lines,records,Numeral.unary,Numeral.targets,List.flatMap_map]
  rfl

theorem width (r : GameRow k p q) (e : Line) (h : e ∈ lines r) : e.1.length = k := by
  unfold lines records at h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  simp [coords]

theorem result (x : Bare.Game) (m : Fin x.players.val → Bool) (s : Fin x.states.val) :
    groups (mask m) (lines (x.rows s)) =
      (proposals (Bare.attach x).game m s).map (List.map Fin.val) := by
  exact (erase _ m (x.rows s).next).trans (congrArg (List.map (List.map Fin.val))
    (exactMenu (Bare.attach x).game m s))

end ATL.Encoding.Listed.Relation.VM.Group
