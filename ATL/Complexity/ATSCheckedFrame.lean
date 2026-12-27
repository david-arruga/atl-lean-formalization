import ATL.Complexity.ATSCheckedRows

/-! A total frame test. Feeding 1 to later circuits on a zero
dimension keeps all circuits total. The separate header tests still
reject a zero dimension or a missing terminator. -/
namespace ATL.Complexity.ATSPromise.Checked
open Encoding Listed ATSRetained.Family

def dim (w : Word) : Block.Positive :=
  ⟨if 0 < Count.amount w then Count.amount w else 1,by split <;> omega⟩

def good (w : Word) := (readHeader w).isSome && decide (0 < Count.amount w)

theorem header (d : Block.Positive) (w : Word) :
    good (putHeader d.val w) = true ∧ dim (putHeader d.val w) = d ∧
      Count.rest (putHeader d.val w) = w := by
  obtain ⟨a,b⟩ := Count.fields (readHeader_putHeader d.val w)
  exact ⟨by simp [good,a,d.property,readHeader_putHeader],
    Subtype.ext (by simp [dim,a,d.property]),b⟩

theorem restore {w : Word} (h : good w = true) :
    w = putHeader (dim w).val (Count.rest w) := by
  rw [good,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [dim,if_pos h.2,Count.split]
  exact (Count.complete w).mp h.1

def players (w : Word) := dim w
def atoms (w : Word) := dim (Count.rest w)
def states (w : Word) := dim (Count.rest (Count.rest w))
def point (w : Word) := Count.rest (Count.rest (Count.rest w))
def data (w : Word) := (point w).drop (indexWidth (states w).val)
def tailBits (w : Word) :=
  Skip.pastRows (players w).val (atoms w).val (states w).val (states w).val (data w)

def passed (w : Word) :=
  good w = true ∧ good (Count.rest w) = true ∧ good (Count.rest (Count.rest w)) = true ∧
  (Destination.result (states w).val (point w)).isSome = true ∧
  Accept (Wire.rows (players w) (atoms w) (states w)) (data w)

def bodyOf (g : Wire.Frame) := (Wire.rows g.players g.atoms g.states).bits g.rows

theorem format (g : Wire.Frame) (r : Word) :
    Wire.frame.bits g ++ r =
    putHeader g.players.val (putHeader g.atoms.val (putHeader g.states.val
      (putIndex g.start [] ++ (bodyOf g ++ r)))) := by
  simp only [Wire.frame,Field.positive,Block.positive,Field.dest,Block.index,
    bodyOf,List.append_assoc,← putHeader_append,List.nil_append]

theorem afterRows (g : Wire.Frame) (r : Word) :
    Skip.pastRows g.players.val g.atoms.val g.states.val g.states.val (bodyOf g ++ r) = r := by
  have t := Skip.rowBoundary g.players.val g.atoms.val g.states.val g.atoms.property
    ((List.finRange g.states.val).map g.rows) r
  rw [List.length_map,List.length_finRange,List.flatMap_map] at t
  exact t

theorem onFrame (g : Wire.Frame) (r : Word) :
    let w := Wire.frame.bits g ++ r
    passed w ∧ players w = g.players ∧ atoms w = g.atoms ∧ states w = g.states ∧
    tailBits w = r := by
  let v := putIndex g.start [] ++ (bodyOf g ++ r)
  have e : Destination.result g.states.val v = some (g.start,bodyOf g ++ r) :=
    (Field.dest g.states.val).roundTrip g.start _
  have l := Destination.remaining e
  have q := header g.states v
  have p := header g.atoms (putHeader g.states.val v)
  have k := header g.players (putHeader g.atoms.val (putHeader g.states.val v))
  dsimp only [v] at k p q e l
  rw [format]
  simp only [passed,players,atoms,states,point,data,tailBits,k.1,k.2.1,k.2.2,p.1,p.2.1,p.2.2,
    q.1,q.2.1,q.2.2,l,afterRows,true_and,and_true]
  rw [k.2.1,k.2.2,p.2.1,p.2.2,q.2.1,e,Option.isSome_some]
  exact ⟨rfl,g.rows,r,rfl⟩

theorem frameIff (w : Word) : (Wire.frame.run w).1.isSome = true ↔ passed w := by
  rw [success]
  constructor
  · rintro ⟨g,r,rfl⟩; exact (onFrame g r).1
  · rintro ⟨k,p,q,s,xs,r,e⟩
    obtain ⟨⟨i,u⟩,h⟩ := Option.isSome_iff_exists.mp s
    have d : data w = u := Destination.remaining h
    have b := ((Field.dest _).exactRead ..).mp h
    change point w = putIndex i [] ++ u at b
    rw [← d,e] at b
    refine ⟨⟨players w,atoms w,states w,i,xs⟩,r,?_⟩
    rw [format]
    exact (restore k).trans (congrArg (putHeader (players w).val)
      ((restore p).trans (congrArg (putHeader (atoms w).val)
        ((restore q).trans (congrArg (putHeader (states w).val) b)))))

end ATL.Complexity.ATSPromise.Checked
