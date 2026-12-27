import ATL.Complexity.ImplicitValidateRow

/-! The common header and the implicit row format determine an exact frame boundary. -/
namespace ATL.Complexity.Implicit.Validate
open Encoding Listed ATSPromise ATSRetained.Family Implicit.Stream
open ATSPromise.Checked

def tailOf (w : Word) :=
  Stream.pastRows (players w).val (atoms w).val (states w).val (states w).val (data w)

def accepted (w : Word) :=
  good w = true ∧ good (Count.rest w) = true ∧ good (Count.rest (Count.rest w)) = true ∧
  (Destination.result (states w).val (point w)).isSome = true ∧
  Accept (Wire.rows (players w) (atoms w) (states w)) (data w)

def bodyOf (g : Guarded.Input) := (Wire.rows g.players g.atoms g.states).bits g.rows

theorem format (g : Guarded.Input) (r : Word) :
    Wire.frame.bits g ++ r =
    putHeader g.players.val (putHeader g.atoms.val (putHeader g.states.val
      (putIndex g.start [] ++ (bodyOf g ++ r)))) := by
  simp only [Wire.frame,Field.positive,Block.positive,Field.dest,Block.index,
    bodyOf,List.append_assoc,← putHeader_append,List.nil_append]

theorem afterRows (g : Guarded.Input) (r : Word) :
    Stream.pastRows g.players.val g.atoms.val g.states.val g.states.val (bodyOf g ++ r) = r := by
  have t := Stream.rowBoundary g.players.val g.atoms.val g.states.val g.atoms.property
    ((List.finRange g.states.val).map g.rows) r
  rw [List.length_map,List.length_finRange,List.flatMap_map] at t
  exact t

theorem onFrame (g : Guarded.Input) (r : Word) :
    let w := Wire.frame.bits g ++ r
    accepted w ∧ players w = g.players ∧ atoms w = g.atoms ∧ states w = g.states ∧
    tailOf w = r := by
  let v := putIndex g.start [] ++ (bodyOf g ++ r)
  have e : Destination.result g.states.val v = some (g.start,bodyOf g ++ r) :=
    (Field.dest g.states.val).roundTrip g.start _
  have l := Destination.remaining e
  have q := header g.states v
  have p := header g.atoms (putHeader g.states.val v)
  have k := header g.players (putHeader g.atoms.val (putHeader g.states.val v))
  dsimp only [v] at k p q e l
  rw [format]
  simp only [accepted,players,atoms,states,point,data,tailOf,k.1,k.2.1,k.2.2,p.1,p.2.1,p.2.2,
    q.1,q.2.1,q.2.2,l,afterRows,true_and,and_true]
  rw [k.2.1,k.2.2,p.2.1,p.2.2,q.2.1,e,Option.isSome_some]
  exact ⟨rfl,g.rows,r,rfl⟩

theorem frameIff (w : Word) : (Wire.frame.run w).1.isSome = true ↔ accepted w := by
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


variable {X : Type} {C : Context X} {k p q : X → Nat} {w : X → Word}

theorem checkedFrame (h : Emit C w) :
    Bit C (fun x => (Wire.frame.run (w x)).1.isSome) ∧
    Num C (fun x => (players (w x)).val) ∧ Num C (fun x => (atoms (w x)).val) ∧
    Num C (fun x => (states (w x)).val) ∧ Emit C (fun x => tailOf (w x)) := by
  obtain ⟨k,a,t⟩ := dimension h
  obtain ⟨p,b,u⟩ := dimension t
  obtain ⟨q,c,v⟩ := dimension u
  obtain ⟨s,_,d⟩ := Destination.read c (fun x => (states (w x)).property) v
  obtain ⟨r,f⟩ := checkedLines a b c (fun x => (players (w x)).property) (fun x => (atoms (w x)).property)
    (fun x => (states (w x)).property) d
  refine ⟨?_,a,b,c,f⟩
  apply Test.toBit
  simp only [frameIff,accepted]
  exact (Test.bit k).both ((Test.bit p).both ((Test.bit q).both ((Test.bit s).both r)))

end ATL.Complexity.Implicit.Validate
