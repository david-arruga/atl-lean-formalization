import ATL.Satisfiability.TreeSolver

/-! Changing the presentation of states and letters without changing
nonemptiness. Transport the chosen clause as a list, preserving every
child even when labels or directions coincide. -/
namespace ATL.AlternatingTree
variable {L Q K X : Type} {d : Nat}

def liftSlot (g : Q → X) (z : Fin d × Q) := (z.1,g z.2)

structure Mapping (M : Machine L Q d) (N : Machine K X d) where
  letter : L → K
  state : Q → X
  initial : state M.start = N.start
  states : ∀ q ∈ M.states, state q ∈ N.states
  accepting : ∀ q, M.accepting q → N.accepting (state q)
  clause : ∀ q a c, c ∈ M.transition q a →
    c.map (liftSlot state) ∈ N.transition (state q) (letter a)

namespace Mapping
variable {M : Machine L Q d} {N : Machine K X d} (F : Mapping M N)
  {V : List (Fin d) → L} (r : Run M V)

noncomputable def push : Run N (F.letter ∘ V) where
  Node := r.Node
  root := r.root
  addr := r.addr
  label x := F.state (r.label x)
  initial := ⟨r.initial.1,(congrArg F.state r.initial.2).trans F.initial⟩
  valid x := F.states _ (r.valid x)
  pick x := (r.pick x).map (liftSlot F.state)
  legal x := F.clause _ _ _ (r.legal x)
  child x z m := r.child x _ (List.mem_map.mp m).choose_spec.1
  follows x z m := by
    let y := (List.mem_map.mp m).choose
    have e : liftSlot F.state y = z := (List.mem_map.mp m).choose_spec.2
    have b := r.follows x y (List.mem_map.mp m).choose_spec.1
    exact ⟨b.1.trans (congrArg (fun t => t :: r.addr x) (congrArg Prod.fst e)),
      (congrArg F.state b.2).trans (congrArg Prod.snd e)⟩

theorem preserves (h : r.Buchi) : (F.push r).Buchi := by
  intro u a b k
  have edges (i : Nat) : r.edge (u i) (u (i+1)) := by
    obtain ⟨z,m,e⟩ := b i
    exact ⟨_,(List.mem_map.mp m).choose_spec.1,e⟩
  obtain ⟨j,l,g⟩ := h u a edges k
  exact ⟨j,l,F.accepting _ g⟩

theorem transfer (h : M.Accepts V) : N.Accepts (F.letter ∘ V) := by
  obtain ⟨s,b⟩ := h
  exact ⟨F.push s,F.preserves s b⟩

end Mapping

structure Coding (M : Machine L Q d) (K X : Type) where
  encode : Q → X
  decode : X → Q
  read : K → L
  write : L → K
  left : ∀ q, decode (encode q) = q
  right : ∀ x, encode (decode x) = x
  letters : ∀ a, read (write a) = a
  alphabet : List K
  covers : ∀ a, a ∈ alphabet

namespace Coding
variable {M : Machine L Q d} (C : Coding M K X)

def recode : Machine K X d where
  alphabet := C.alphabet
  covers := C.covers
  states := M.states.map C.encode
  start := C.encode M.start
  initial := List.mem_map.mpr ⟨_,M.initial,rfl⟩
  accepting x := M.accepting (C.decode x)
  transition x a := (M.transition (C.decode x) (C.read a)).map (List.map (liftSlot C.encode))
  closed x a c h z m := by
    obtain ⟨b,u,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,g,rfl⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨_,M.closed _ _ b u _ g,rfl⟩

def forward : Mapping M C.recode where
  letter := C.write
  state := C.encode
  initial := rfl
  states q h := List.mem_map.mpr ⟨q,h,rfl⟩
  accepting q h := by change M.accepting (C.decode (C.encode q)); rw [C.left]; exact h
  clause q a c h := by
    apply List.mem_map.mpr
    exact ⟨c,by rw [C.left,C.letters]; exact h,rfl⟩

def backward : Mapping C.recode M where
  letter := C.read
  state := C.decode
  initial := C.left _
  states x m := by
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
    rw [C.left]
    exact h
  accepting _ h := h
  clause x a c h := by
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
    have eq : liftSlot (d := d) C.decode ∘ liftSlot C.encode = id := by
      funext z
      simp [liftSlot,C.left]
    rw [List.map_map,eq,List.map_id]
    exact m

theorem equivalent : (∃ V, C.recode.Accepts V) ↔ ∃ V, M.Accepts V :=
  ⟨fun ⟨_,h⟩ => ⟨_,C.backward.transfer h⟩,fun ⟨_,h⟩ => ⟨_,C.forward.transfer h⟩⟩

theorem transition (x : X) (a : K) (Y : Fin d × X → Prop) :
    Satisfies (C.recode.transition x a) Y ↔
      Satisfies (M.transition (C.decode x) (C.read a)) (fun z => Y (liftSlot C.encode z)) := by
  constructor
  · rintro ⟨c,m,h⟩
    obtain ⟨b,u,rfl⟩ := List.mem_map.mp m
    exact ⟨b,u,fun z k => h _ (List.mem_map.mpr ⟨z,k,rfl⟩)⟩
  · rintro ⟨b,u,h⟩
    refine ⟨_,List.mem_map.mpr ⟨b,u,rfl⟩,?_⟩
    intro z m
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
    exact h _ k

end Coding
end ATL.AlternatingTree
