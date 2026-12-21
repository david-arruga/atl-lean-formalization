import ATL.Encoding.ArrivalTaggedEndpoint

/-! A sequential cache for one dictionary row. Frame each action word
by its unary bit length and follow it by the fixed-width hit field. -/
namespace ATL.Encoding.Listed.Forward.Tape
open Tags Wire.Pull.Header

def frame (x : Item) := putHeader x.1.length [] ++ x.1 ++ x.2

def stream (xs : List Item) := xs.flatMap frame

structure Scan where
  fields : List Word
  rest : Word
  probes : Nat
  passed : Nat
  deriving Repr, DecidableEq

/-- Count the header once and each data digit twice for take and drop.
Action inspections are separate. The input is internally generated. -/
def scan (w a i : Nat) : Nat → Word → Option Scan
  | 0, u => some ⟨[],u,0,0⟩
  | n+1, u => do
    let (l,v) ← readHeader u
    let h := ActionBits.inspect i a (v.take l)
    let t := v.drop l
    let tag := t.take w
    let r ← scan w a i n (t.drop w)
    some ⟨if h.1 then tag::r.fields else r.fields,r.rest,h.2+r.probes,
      (l+1)+2*l+2*w+r.passed⟩

def passed (xs : List Item) :=
  (xs.map fun x => (x.1.length+1)+2*x.1.length+2*x.2.length).sum

theorem scan_eq (w a i : Nat) (xs : List Item) (tail : Word)
    (ok : ∀ x ∈ xs, x.2.length = w) :
    scan w a i xs.length (stream xs ++ tail) =
      some ⟨(select a i xs).1,tail,(select a i xs).2,passed xs⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,t⟩ := x
    have e : t.length = w := ok (p,t) (by simp)
    have h := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,scan]
    have eq : stream ((p,t)::xs) ++ tail =
        putHeader p.length (p ++ (t ++ (stream xs ++ tail))) := by
      simp only [stream,List.flatMap_cons,frame,List.append_assoc,← putHeader_append,
        List.nil_append]
    rw [eq,readHeader_putHeader]
    subst w
    simp only [bind,Option.bind_some,List.take_left,List.drop_left,h,select,passed,
      List.map_cons,List.sum_cons]
    <;> rfl

theorem widths (u b : Nat) (ws : List Word) (h : b+ws.length ≤ u) :
    ∀ x ∈ (mark u (build b) ws).1, x.2.length = indexWidth u := by
  induction ws generalizing b with
  | nil => simp [mark]
  | cons w ws ih =>
    rw [List.length_cons] at h
    intro x hx
    rw [mark] at hx
    rcases List.mem_cons.mp hx with rfl | tail
    · simp only [field_eq (⟨b,by omega⟩ : Fin u),putIndex_length,List.length_nil,Nat.add_zero]
    · exact ih (b+1) (by omega) x tail

theorem metrics (u b : Nat) (ws : List Word) (h : b+ws.length ≤ u) :
    let xs := (mark u (build b) ws).1
    xs.length = ws.length ∧
    (stream xs).length = 2*ActionBits.size ws + ws.length*(1+indexWidth u) ∧
    passed xs = 3*ActionBits.size ws + ws.length*(1+2*indexWidth u) := by
  induction ws generalizing b with
  | nil => simp [mark,stream,passed,ActionBits.size]
  | cons w ws ih =>
    rw [List.length_cons] at h
    obtain ⟨l,s,p⟩ := ih (b+1) (by omega)
    rw [build] at l s p
    have f : (field u (build b)).length = indexWidth u := by
      simp [field_eq (⟨b,by omega⟩ : Fin u),putIndex_length]
    simp only [stream,passed,ActionBits.size] at s p
    simp only [mark,List.length_cons,l,stream,List.flatMap_cons,frame,List.length_append,
      f,putHeader_length,List.length_nil,passed,ActionBits.size,List.map_cons,List.sum_cons,
      Nat.succ_mul ws.length,true_and]
    omega

end ATL.Encoding.Listed.Forward.Tape
