import ATL.Encoding.ArrivalHeadPhases

/-! A record uses exactly the unary length, bit payload and tag in
Tape.frame. The cache itself needs no extra marks or random access. -/
namespace ATL.Encoding.Listed.Forward.Head
open State Tags

def save (b : Bool) (t : Word) (o : Sink) : Sink :=
  if b then ⟨t.reverse ++ o.bits,o.hits+1⟩ else o

def price (q : Query) (x : Item) :=
  2*x.1.length + 2*x.2.length + debt (x.1.foldl feed q) + 4

theorem cycle (p t l r : Word) (a i : Nat) (o : Sink) :
    let q := start a i
    let x := (p,t)
    run (price q x) (header l (Tape.frame x ++ r) q t.length 0 o) =
      header ((Tape.frame x).reverse ++ l) r q t.length 0
        (save (ActionBits.inspect i a p).1 t o) := by
  let q := start a i
  let z := p.foldl feed q
  have bal : home z = q := (account q p).1
  have sel : answer (p.foldl feed q) = (ActionBits.inspect i a p).1 := inspect p a i 0 0
  have cost : price q (p,t) = (p.length+1) + (p.length +
      ((t.length + (t.length + (debt z+1) + 1)) + 1)) := by
    change 2*p.length + 2*t.length + debt z + 4 = _
    omega
  have input : Tape.frame (p,t) ++ r = putHeader p.length (p ++ (t ++ r)) := by
    simp [Tape.frame,List.append_assoc,← putHeader_append]
  change run (price q (p,t)) (header l _ q _ _ o) = header _ r q _ _ _
  rw [cost,input,add,read_length,Nat.zero_add,add,read_body,run,step,add,read_tag,
    Nat.zero_add,run,step,add,restore_width,Nat.zero_add,restore_query,bal]
  simp only [Tape.frame,List.reverse_append,List.append_assoc,copy,sel,save]
  cases (ActionBits.inspect i a p).1 <;> rfl

theorem price_bound (a i : Nat) (x : Item) :
    price (start a i) x + (Tape.frame x).length ≤ 5 * Tape.passed [x] := by
  have h := (account (start a i) x.1).2
  simp only [debt,start] at h
  simp only [price,Tape.passed,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Tape.frame,List.length_append,putHeader_length,List.length_nil,debt,start]
  omega

end ATL.Encoding.Listed.Forward.Head
