import ATL.Encoding.ArrivalTicketBound

/-! Generate and frame from the menu bits. The executable scheduler
carries only the resulting binary register between rows. -/
namespace ATL.Encoding.Listed.Forward.Ticket
open Wire.Pull.Header Slices Tags
variable {k p : Nat}

def setup (N : Nat) (s c : Word) : Word × Word :=
  let z := Local.execute prog (budget N) (boot (Layer.compute N s) c)
  (z.data.right,z.data.width)

theorem setup_eq (N u b : Nat) (d : Menus k) (c : Word) (rep : Represents u b c)
    (h : b+entries d ≤ u) (l : Layer.time d ≤ Layer.budget N)
    (t : time u b (ActionBits.store d) ≤ budget N) :
    setup N (MenuControl.input d) c =
      (cache u b (ActionBits.store d),finish (ActionBits.store d) c) ∧
    Represents u (b+entries d) (finish (ActionBits.store d) c) := by
  have g : b+(ActionBits.store d).length ≤ u := by rw [Tags.count]; exact h
  have f := (batch u b _ c [] g rep).2
  rw [Tags.count] at f
  rw [setup,Layer.compute,Local.agrees Layer.prog,Local.extend _ (Layer.generated d) rfl l,
    Local.agrees]
  change ((Local.run prog _ (boot (Layer.stream (ActionBits.store d)) c)).data.right,
    (Local.run prog _ (boot (Layer.stream (ActionBits.store d)) c)).data.width) = _ ∧ _
  rw [Local.extend _ (ready g rep) rfl t]
  exact ⟨rfl,f⟩

def drive (N u : Nat) : Word → List (Part k p) → Word → Option Word
  | _,[],o => some o
  | c,r::rs,o => do
    let s := MenuControl.input r.menus
    let a := setup N s c
    let z ← Stack.call s a.1 (indexWidth u) (MenuControl.push r.labels.toList o)
    drive N u a.2 rs z

theorem drive_eq (N u b : Nat) (rs : List (Part k p)) (c o : Word)
    (rep : Represents u b c) (h : b+volume rs ≤ u)
    (l : ∀ r ∈ rs, Layer.time r.menus ≤ Layer.budget N)
    (t : elapsed u b rs ≤ budget N) :
    drive N u c rs o = Stack.drive u (build b) (rs.map Generate.prepare) o := by
  induction rs generalizing b c o with
  | nil => rfl
  | cons r rs ih =>
    change b + (entries r.menus + volume rs) ≤ u at h
    rw [elapsed] at t
    obtain ⟨e,g⟩ := setup_eq N u b r.menus c rep (by omega) (l r (by simp)) (by omega)
    rw [drive,List.map_cons,Stack.drive]
    simp only [e,Generate.prepare,Generate.words,final_counter,Tags.count,cache]
    exact congrArg (Option.bind _) (funext fun z => ih _ _ z g (by omega)
      (fun a ha => l a (List.mem_cons_of_mem _ ha)) (by omega))

end ATL.Encoding.Listed.Forward.Ticket
