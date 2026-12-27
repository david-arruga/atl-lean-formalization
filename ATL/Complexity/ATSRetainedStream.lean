import ATL.Complexity.ATSRetainedTransfer
import ATL.Complexity.ATSPrintIndexVisits

/-! A stream producer is asked to return only one word. All dimensions
in this interface describe the proof, not additional input tracks. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSOracleTape
variable {s k j e : Nat} {m n : Word → Nat} {t : Word → Word}

def single (t : Word → Word) (w : Word) (_ : Unit) := t w

inductive Gauge where
  | width | pred | count

def measures (u v : Nat) : Stacks Gauge Bool
  | .width => unary u
  | .pred => unary (u-1)
  | .count => unary v

def shape (seq : Bool) (m n p : Nat) :=
  measures (ATSPrintSizes.base seq m p+1) (ATSPrintSizes.size seq n p)

theorem literal (seq : Bool) (s k j : Nat) :
    Generates s k j (fun _ (_ : Unit) => unary (if seq then 2 else 1)) := by
  apply (setup s k j).bind (e:=7) (ATSPrintSizes.program false) (fun _ => none)
    (fun _ => some (if seq then .two else .one))
  intro w
  refine ⟨ATSPrintSizes.finish false 0 0 0,?_,rfl,?_⟩
  · have u : (ATSPrintSizes.program false).enter (fun _ : ATSPrintSizes.Track =>
        (none : Option Setup.Axis)) (Setup.values w ((w.length+2)^s) ((w.length+2)^k)
          ((w.length+2)^j)) = ATSPrintSizes.entry false 0 0 0 := by
      unfold Program.enter ATSPrintSizes.entry
      congr 1
      funext i
      cases i <;> rfl
    rw [u]
    exact (ATSPrintSizes.runs false 0 0 0).mono
      (Nat.le_trans (by decide : 20*(0+0+0+2)^2 ≤ 2^7)
        (Nat.pow_le_pow_left (by omega) _))
  · cases seq <;> rfl

def pickRoot : ATSPrintRoot.Track → Option (Gauge ⊕ Setup.Axis)
  | .size => some (.inl .count)
  | .period => some (.inr .rounds)
  | _ => none

theorem measuredRoot (h : Generates s k j
    (fun w => shape true (m w) (n w) (rounds s w)))
    (lim : ∀ w : Word, Fits ((w.length+2)^e) (m w) (n w) (rounds s w)
      ((8*n w+3)*rounds s w)) :
    Generates s k j (fun w (_ : Unit) => unary ((8*n w+3)*(rounds s w-1)+2)) := by
  apply (h.pair (setup s k j)).bind (e:=e*2+7) ATSPrintRoot.program pickRoot
    (fun _ => some .result)
  intro w
  have pos : 0 < rounds s w := Nat.pow_pos (by omega)
  let g := Sum.elim (shape true (m w) (n w) (rounds s w))
    (Setup.values w ((w.length+2)^s) ((w.length+2)^k) ((w.length+2)^j))
  obtain ⟨y,path,ok,eq⟩ := ATSPrintRoot.enter pickRoot g
    (8*n w+3) (rounds s w) pos rfl rfl rfl rfl
  exact ⟨y,path.mono (charges (lim w)).2,ok,funext (fun _ => eq)⟩

def sequencePorts : Final.Field → Option (Gauge ⊕ Unit ⊕ Setup.Axis ⊕ Unit ⊕ Unit)
  | .players => some (.inl .width)
  | .count => some (.inl .pred)
  | .size => some (.inl .count)
  | .table => some (.inr (.inl ()))
  | .depth => some (.inr (.inr (.inl .rounds)))
  | .start => some (.inr (.inr (.inr (.inl ()))))
  | .atoms => some (.inr (.inr (.inr (.inr ()))))

def clausePorts : Final.Field → Option (Gauge ⊕ Unit ⊕ Unit)
  | .players => some (.inl .width)
  | .count => some (.inl .pred)
  | .size => some (.inl .count)
  | .table => some (.inr (.inl ()))
  | .atoms => some (.inr (.inr ()))
  | _ => none

theorem measuredSeq (g : Generates s k j (single t))
    (h : Generates s k j (fun w => shape true (m w) (n w) (rounds s w)))
    (lim : ∀ w : Word, Fits ((w.length+2)^e) (m w) (n w) (rounds s w)
      ((8*n w+3)*rounds s w)) :
    Generates s k j (fun w => fields true (m w) (n w) (rounds s w) (t w)) := by
  have root := measuredRoot h lim
  have r := (h.pair (g.pair ((setup s k j).pair (root.pair (literal true s k j))))).route sequencePorts
  refine Eq.mp (congrArg (Generates s k j) ?_) r
  funext w i
  cases i <;> rfl

theorem measuredOne (g : Generates 0 k j (single t))
    (h : Generates 0 k j (fun w => shape false (m w) (n w) 1)) :
    Generates 0 k j (fun w => fields false (m w) (n w) 1 (t w)) := by
  have r := (h.pair (g.pair (literal false 0 k j))).route clausePorts
  refine Eq.mp (congrArg (Generates 0 k j) ?_) r
  funext w i
  cases i <;> rfl

end ATL.Complexity.ATSRetained
