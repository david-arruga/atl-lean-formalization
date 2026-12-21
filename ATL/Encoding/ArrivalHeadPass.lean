import ATL.Encoding.ArrivalHeadFrame

/-! The cache head crosses every bit once in each direction. Sink
prefixes are preserved, including when there are no matches. -/
namespace ATL.Encoding.Listed.Forward.Head
open State Tags

def collect (ts : List Word) (o : Sink) : Sink :=
  ⟨ts.flatten.reverse ++ o.bits,o.hits+ts.length⟩

def forward (a i : Nat) (xs : List Item) := (xs.map (price (start a i))).sum

theorem traversal (xs : List Item) (l r : Word) (a i w : Nat) (o : Sink)
    (ok : ∀ x ∈ xs, x.2.length = w) :
    let q := start a i
    run (forward a i xs) (header l (Tape.stream xs ++ r) q w 0 o) =
      header ((Tape.stream xs).reverse ++ l) r q w 0 (collect (select a i xs).1 o) := by
  induction xs generalizing l o with
  | nil => simp [collect,select,Tape.stream,forward,run]
  | cons x xs ih =>
    obtain ⟨p,t⟩ := x
    have e : t.length = w := ok (p,t) (by simp)
    have h (l o) := ih l o (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    subst w
    have f : forward a i ((p,t)::xs) = price (start a i) (p,t) + forward a i xs := rfl
    have s : Tape.stream ((p,t)::xs) = Tape.frame (p,t) ++ Tape.stream xs := rfl
    dsimp only
    rw [f,s,List.append_assoc,add,cycle,h,List.reverse_append,List.append_assoc,select]
    cases  (ActionBits.inspect i a p).1 <;> simp [save,collect,List.append_assoc]
    omega

def time (a i : Nat) (xs : List Item) :=
  forward a i xs + (Tape.stream xs).length + 2

def init (a i w : Nat) (t : Word) (o : Sink) := header [] t (start a i) w 0 o

theorem pass (xs : List Item) (a i w : Nat) (o : Sink)
    (ok : ∀ x ∈ xs, x.2.length = w) :
    run (time a i xs) (init a i w (Tape.stream xs) o) =
      done (Tape.stream xs) (start a i) w (collect (select a i xs).1 o) := by
  have h := traversal xs [] [] a i w o ok
  simp only [List.append_nil] at h
  rw [time,init,Nat.add_assoc,add,h,run,step,← List.length_reverse (as := Tape.stream xs),
    return_head,List.reverse_reverse,List.append_nil]

theorem budget (a i : Nat) (xs : List Item) :
    time a i xs ≤ 5*Tape.passed xs + 2 := by
  induction xs with
  | nil => simp [time,forward,Tape.passed,Tape.stream]
  | cons x xs ih =>
    have h := price_bound a i x
    simp only [time,forward,Tape.stream,Tape.passed,List.map_cons,List.sum_cons,
      List.flatMap_cons,List.length_append,List.map_nil,List.sum_nil] at h ih ⊢
    omega

end ATL.Encoding.Listed.Forward.Head
