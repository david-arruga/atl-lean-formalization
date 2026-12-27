import ATL.Complexity.ATSStackWriterSeed

/-! Silent simulation on the nonnegative part of the ordinary machine
tape. The transducer uses natural addresses. The first-halt assumption
rules out entering the output phase during the simulated prefix. -/
namespace ATL.Complexity.ATSStack.Writer

variable {n a : Nat} (M : Machine n a) (readout : Symbol a → Option Bool)

def Sim (w : List Bool) (t : Nat) (c : Config n a) : Prop :=
  At M readout w t (.sim c.control) 0 c.head.toNat (fun j => c.tape (j : Nat)) []

theorem move (j : Int) (m : Motion) (h : 0 ≤ j) :
    Transducer.move j.toNat m = (j + m.offset).toNat := by
  cases m <;> simp only [Transducer.move, Motion.offset] <;> omega

theorem store (c : Config n a) (y : Symbol a) (h : 0 ≤ c.head) :
    (fun j : Nat => if j = c.head.toNat then y else c.tape j) =
    (fun j : Nat => if (j : Int) = c.head then y else c.tape j) := by
  funext j
  simp only [show j = c.head.toNat ↔ (j : Int) = c.head by omega]

variable {M readout} {w : List Bool} {t : Nat} {c : Config n a}

theorem Sim.step (h : Sim M readout w t c) (safe : 0 ≤ c.head)
    (live : M.answer c.control = none) :
    Sim M readout w (t+1) (M.tick c) := by
  let cmd := M.transition c.control (c.tape c.head)
  have e := At.advance h rfl (.sim cmd.target) .stay cmd.write cmd.move none (by
    simp only [micro,live,Int.toNat_of_nonneg safe]; rfl)
  rw [move c.head cmd.move safe,store c cmd.write safe] at e
  rw [Machine.tick,live]
  exact e

theorem Sim.begin_send (h : Sim M readout w t c) {b : Bool}
    (halt : M.answer c.control = some b) :
    At M readout w (t+1) .send 0 c.head.toNat (fun j => c.tape (j : Nat)) [] :=
  At.same h rfl .send .stay .stay (by rw [micro,halt])

theorem simulate (M : Machine n a) (readout : Symbol a → Option Bool) (w : List Bool)
    (i : Nat) (live : ∀ j < i, M.observe w j = none)
    (safe : ∀ j < i, 0 ≤ (M.run w j).head) :
    Sim M readout w (2*w.length+4+i) (M.run w i) := by
  induction i with
  | zero => exact seeded M readout w
  | succ i ih =>
    rw [Machine.run]
    exact (ih (fun j hj => live j (by omega)) (fun j hj => safe j (by omega))).step
      (safe _ (by omega)) (live _ (by omega))

theorem sending (M : Machine n a) (readout : Symbol a → Option Bool) {i : Nat} {b : Bool}
    (h : M.FirstHalt w i b) (safe : ∀ j < i, 0 ≤ (M.run w j).head) :
    At M readout w (2*w.length+4+i+1) .send 0 (M.run w i).head.toNat
      (fun j => (M.run w i).tape (j : Nat)) [] :=
  (simulate M readout w i h.2 safe).begin_send h.1

end ATL.Complexity.ATSStack.Writer
