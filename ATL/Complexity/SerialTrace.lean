import ATL.Complexity.SerialControl

namespace ATL.Complexity.Serial
open Transducer Encoding
variable {w : Word} {B : Nat} {s t : State} {b : Bool} {v : Word} {p : Prog}

def loc (q : PC) (i : Position w) (s : State) : Site w := ⟨q,i,s.head,s.tape⟩

theorem entry (p : Prog) (k : List Frame) : PC.exec p k ∈ nodes p k := by
  cases p <;> simp [nodes]

theorem leave (p : Prog) (k : List Frame) (b : Bool) : PC.ret b k ∈ nodes p k := by
  cases p <;> cases b <;> simp [nodes]

theorem Run.trace (g : Run w B p s t b v) (a : s.head ≤ B)
    (k : List Frame) {i : Position w} (h : Here w s.rest i) :
    ∃ j, Here w t.rest j ∧
      Trace (nodes p k) B (loc (.exec p k) i s) (loc (.ret b k) j t) v := by
  induction g generalizing k i with
  | @atom r s c e room =>
    refine ⟨_,here_next h c.take,?_⟩
    have d : issue (.exec (.atom r) k) (read w i) (s.tape s.head) =
        ⟨.ret c.flag k,if c.take then .right else .stay,c⟩ := by
      simp only [issue,here_digit h,e]
    exact Trace.one (x := loc (.exec (.atom r) k) i s) rfl (entry ..) d room
  | reset => exact ⟨_,first_here _,rewind a (entry ..) _⟩
  | @branch p x y s t u b c v z first next ih jh =>
    let f := Frame.choose x y :: k
    let L := nodes (.branch p x y) k
    have sub : nodes p f ⊆ L := by simp [L,nodes,f,List.subset_def]; grind
    have sub' : nodes (if b then x else y) k ⊆ L := by
      cases b <;> simp [L,nodes,List.subset_def] <;> grind
    obtain ⟨j,hj,g⟩ := ih a f h
    obtain ⟨l,hl,r⟩ := jh (first.room a) k hj
    have start : Trace L B (loc (.exec (.branch p x y) k) i s)
        (loc (.exec p f) i s) [] := jump (entry ..) rfl rfl a
    have mid : Trace L B (loc (.ret b f) j t)
        (loc (.exec (if b then x else y) k) j t) [] :=
      jump (sub (leave p f b)) rfl rfl (first.room a)
    exact ⟨_,hl,.join (.join start (g.lift sub)) (.join mid (r.lift sub'))⟩
  | @done p s t v g ih =>
    let f := Frame.again p :: k
    let L := nodes (.loop p) k
    have sub : nodes p f ⊆ L := by simp [L,nodes,f,List.subset_def]; grind
    obtain ⟨j,hj,r⟩ := ih a f h
    have start : Trace L B (loc (.exec (.loop p) k) i s)
        (loc (.exec p f) i s) [] := jump (entry ..) rfl rfl a
    have mid : Trace L B (loc (.ret false f) j t) (loc (.ret false k) j t) [] :=
      jump (sub (leave p f false)) rfl rfl (g.room a)
    exact ⟨_,hj,by simpa using Trace.join start ((r.lift sub).join mid)⟩
  | @more p s t u v z g _ ih jh =>
    let f := Frame.again p :: k
    let L := nodes (.loop p) k
    have sub : nodes p f ⊆ L := by simp [L,nodes,f,List.subset_def]; grind
    obtain ⟨j,hj,r⟩ := ih a f h
    obtain ⟨l,hl,d⟩ := jh (g.room a) k hj
    have start : Trace L B (loc (.exec (.loop p) k) i s)
        (loc (.exec p f) i s) [] := jump (entry ..) rfl rfl a
    have mid : Trace L B (loc (.ret true f) j t) (loc (.exec (.loop p) k) j t) [] :=
      jump (sub (leave p f true)) rfl rfl (g.room a)
    exact ⟨_,hl,.join (.join start (r.lift sub)) (.join mid d)⟩

end ATL.Complexity.Serial
