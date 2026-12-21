import ATL.Encoding.ArrivalGaugeOutput

/-! First halts and exact registers for the two width calls and the
initial address. The latter requires a strictly live identifier. -/
namespace ATL.Encoding.Listed.Forward.Gauge
open Stack Wire.Pull.Header

def widthTime (n : Nat) :=
  (1 + (cost (n-1) [] + ((1+n) + ((build (n-1)).digits.length+2)))) + 1

def addressTime (u q : Nat) :=
  (cost q (List.replicate (indexWidth u) false) + (1+q)) + 1

def loadWidth (f : Bank Word) (n : Nat) := st f .skip n 0 [] [] 0 []
def sized (j : Job) (f : Bank Word) (n : Nat) :=
  st f .done n 0 [] [] (indexWidth n) (zeros j (indexWidth n))

theorem width (j : Job) (f : Bank Word) (n : Nat) (pos : 0 < n) (h : j ≠ .address) :
    let x := loadWidth f n
    Local.run (prog j) (widthTime n) x = sized j f n ∧
    ∀ i, (prog j).final (Local.run (prog j) i x).pc = true ↔ widthTime n ≤ i := by
  intro x
  have g : Local.run (prog j) 1 x = ready f (n-1) 1 [] := by
    cases n with
    | zero => contradiction
    | succ n => rfl
  have e := width_out j f n (build (n-1)).digits.reverse h
  have a := width_eq n
  rw [pad_length] at a
  rw [List.length_reverse,a] at e
  have pre : Local.run (prog j) (widthTime n - 1) x =
      st f .emit n 0 [] [] (indexWidth n) (zeros j (indexWidth n)) := by
    rw [widthTime,Nat.add_sub_cancel,Local.add,g,Local.add,loop,
      show 1+(n-1) = n by omega,minimal,Local.add,return_marks,e]
  exact Local.halt _ pre rfl rfl rfl

def seed (f : Bank Word) (u q : Nat) :=
  ready f q 0 (List.replicate (indexWidth u) false)

def seeded (f : Bank Word) (u q : Nat) :=
  st f .done q 0 (Tags.field u (build q)) [] 0 []

theorem address (f : Bank Word) (u q : Nat) (h : q < u) :
    let x := seed f u q
    Local.run (prog .address) (addressTime u q) x = seeded f u q ∧
    ∀ i, (prog .address).final (Local.run (prog .address) i x).pc = true ↔ addressTime u q ≤ i := by
  intro x
  have pre : Local.run (prog .address) (addressTime u q - 1) x =
      st f .restore q 0 (Tags.field u (build q)) [] 0 [] := by
    unfold x seed
    rw [addressTime,Nat.add_sub_cancel,Local.add,loop,Nat.zero_add,return_marks,padded _ _ h]
  exact Local.halt _ pre rfl rfl rfl

end ATL.Encoding.Listed.Forward.Gauge
