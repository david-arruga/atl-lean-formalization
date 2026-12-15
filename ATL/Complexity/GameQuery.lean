import ATL.Complexity.FrameLayout

/-! A physical call for one controllable-predecessor bit. The
successor truth stream is an explicit input obligation, not an oracle. -/
namespace ATL.Complexity.GameQuery
open Encoding RegionPass FrameLayout ProfileRank RankPredecessor DecisionLink

variable (x : GameInput) (s : Fin x.states.val) (c : Vector Bool x.players.val)
  (r : Report x.states.val)

def hits := (fullProfiles (x.rows s).menus).map (fun j => atS r ((x.rows s).next j))

theorem length : (hits x s r).length = entries (x.rows s).menus := by
  rw [hits,List.length_map,fullProfiles_length]

theorem stream {w : Word} (h : decodeGame w = some x) :
    (List.range (entries (x.rows s).menus)).map (hit x w s r) = hits x s r := by
  unfold hits
  apply List.ext_getElem (by simp [fullProfiles_length])
  intro i l u
  rw [List.getElem_map,List.getElem_range]
  obtain ⟨j,e⟩ := RankAgreement.onto (x.rows s).menus i (by simpa using l)
  subst i
  rw [hit_eq x h,List.getElem_map]
  have lt : rank (x.rows s).menus j < (fullProfiles (x.rows s).menus).length := by
    rw [fullProfiles_length]; exact below _ _
  have g := at_rank (x.rows s).menus j
  rw [List.getElem?_eq_getElem lt,Option.some.injEq] at g
  rw [g]

theorem maskOrder : (List.finRange x.players.val).map (fun i => c[i.val]) = c.toList := by
  apply List.ext_getElem (by simp)
  intro i l u
  simp

variable (l y z : WidthControl.Strip)

def frame := input (menus (x.rows s).menus) c.toList (hits x s r) l y z

def position : Int := (l.length : Int)+(menus (x.rows s).menus).length

theorem call :
    let N := (encodeGame x).length
    let i := position x s l
    let tape := frame x s c r l y z
    ∃ t ≤ 21*(N+2)^3, Call FrameQuery.machine i tape t (atS (RegionPass.next x c r) s) i tape := by
  have h : decodeGame (encodeGame x) = some x := by simp
  obtain ⟨a,b⟩ := SearchBounds.fits x s h
  obtain ⟨t,le,p⟩ := FrameQuery.search (x.rows s).menus (fun i => c[i.val])
    (hit x (encodeGame x) s r) l y z x.players.property
  have e : MenuCall.pos l (x.rows s).menus = position x s l := by
    unfold MenuCall.pos position menus
    omega
  rw [rawInput,maskOrder,stream x s r h,e] at p
  refine ⟨t,Nat.le_trans le (FrameQuery.bound (GameBounds.decoded h).players a b),?_⟩
  rw [← RankPredecessor.bit x h]
  exact p

theorem semantic {P : Fin x.states.val → Prop} (rep : Represents r P) :
    let i := position x s l
    let tape := frame x s c r l y z
    ∃ t ≤ 21*((encodeGame x).length+2)^3, ∃ b,
      Call FrameQuery.machine i tape t b i tape ∧
        (b = true ↔ x.game.toModel.cpre (InputFormula.members c) P s) := by
  obtain ⟨t,le,p⟩ := call x s c r l y z
  exact ⟨t,le,_,p,next_correct x c rep s⟩

end ATL.Complexity.GameQuery
