import ATL.Encoding.RelationStackPrefix

/-! Compile a finite script with its own fence and route its output.
The point lookup consumes the existing unary headers and the live
width, writes a read instruction and enters the reversed-code loader. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

variable {R : Type}

abbrev ScriptPC (c : Script.Cmd) := Script.PC (Script.code c)
def entryPC (c : Script.Cmd) := Script.pc (Script.code c) 0

def scriptStage (c : Script.Cmd) (q : R) (plan : Plan Port) :=
  before (Script.program c) (entryPC c) (fun _ => blank) (fun _ _ => (q,plan))

theorem script_transfer {c : Script.Cmd} {x y t} (h : Script.Runs c x y t)
    (q : R) (plan : Plan Port) :
    Transfer (scriptStage c q plan) (entryPC c) (pack x) (t+2) q (apply plan (pack y)) := by
  obtain ⟨eq,first⟩ := Script.first h
  have g := before_run (Script.program c) (entryPC c) (fun _ => blank)
    (fun _ _ => (q,plan)) (Script.entry c x) (t+1) ((first _).mpr (Nat.le_refl _))
      (fun j lt => Bool.eq_false_iff.mpr (fun f => Nat.not_le_of_gt lt ((first j).mp f)))
  rw [eq] at g
  exact g

def routeOut : Plan Port := fun i => (if i.val = 10 then some 14 else none,.keep)

theorem route_out (s : Script.Data) :
    apply routeOut (pack s) = initialData loaded s.out := by
  rw [pending_eq,← pack_unpack (apply _ _)]
  rfl

def pointStage := scriptStage Framed.write loaded.start routeOut
def pointed := chain pointStage loaded

def pointData (r i j : Nat) (o : Word) :=
  pack (Framed.ready {} (putHeader i []) (putHeader j []) r o)

theorem point_transfer (r i j : Nat) (o : Word) :
    Transfer pointStage pointStage.start (pointData r i j o) (Framed.time r i j+2)
      loaded.start (initialData loaded (Gather.push (Framed.bits r i j) o)) := by
  have h := script_transfer (Framed.read {} [] [] r i j o) loaded.start routeOut
  rw [route_out] at h
  exact h

variable {q r p : Nat} (X : Table q p) (Y : Table r p) (back : Bool) (i : Key q r)

def beforePoint := pointData r i.1.val i.2.val (rounds X Y back (q*r)).reverse

theorem point_program :
    Transfer pointStage pointStage.start (beforePoint X Y back i) (Cell.readTime i+2)
      loaded.start (initialData loaded (VM.program X Y back i.1 i.2).reverse) := by
  have h := point_transfer r i.1.val i.2.val (rounds X Y back (q*r)).reverse
  rw [show Framed.bits r i.1.val i.2.val = (Expr.read i).bits addr by
    rw [Expr.bits,rowMajor]; rfl] at h
  rw [VM.program,List.reverse_append]
  exact h

def pointSweeps (z : Instance) (back : Bool) :=
  Cell.readTime (z.left.start,z.point)+2+loadSweeps z back

def queryBank (z : Instance) (back : Bool) :=
  beforePoint (Initial.left z) (Initial.right z) back (z.left.start,z.point)

theorem pointed_first (z : Instance) (back : Bool) :
    First pointed pointed.start (queryBank z back) (pointSweeps z back) (VM.decision z back) :=
  transfer _ _ (point_program (Initial.left z) (Initial.right z) back (z.left.start,z.point))
    (loaded_generated z back)

theorem pointed_result (z : Instance) (back : Bool) (ok : legal z) :
    ∃ b, First pointed pointed.start (queryBank z back) (pointSweeps z back) b ∧
      (b = true ↔ Related z back ok) :=
  ⟨_,pointed_first z back,VM.semantic z back ok⟩

theorem point_clock (z : Instance) (back : Bool) :
    2*pointSweeps z back =
      2*(Cell.readTime (z.left.start,z.point)+1)+1+VM.Pipeline.loadTime back z+4 := by
  have h := load_time z back
  unfold pointSweeps
  omega

end ATL.Encoding.Listed.Relation.StackSweep
