import ATL.Encoding.ArrivalStackSimulation

/-! Enter with the unary menu input, a framed bit cache, a unary
width and an arbitrary output prefix. All temporary stacks end empty. -/
namespace ATL.Encoding.Listed.Forward.Stack
open Wire.Pull.Header Slices
variable {k p : Nat}

def boot (s c : Word) (w : Nat) (o : Word) : Config :=
  ⟨⟨.load,none⟩,base s 0 c w 0 0 o⟩

def terminal (c : Word) (w k : Nat) (o : Word) : Config :=
  ⟨⟨.done,none⟩,base [] 0 c w k 0 o⟩

theorem frozen (c : Word) (w k : Nat) (o : Word) (n : Nat) :
    run rule n (terminal c w k o) = terminal c w k o := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem complete (xs : List Tags.Item) (d : Menus k) (w : Nat) (o : Word)
    (ok : ∀ x ∈ xs, x.2.length = w) :
    let c := Tape.stream xs
    run rule (MenuControl.time xs 0 d + 1) (boot (MenuControl.input d) c w o) =
      terminal c w k (MenuControl.push (MenuControl.bits xs 0 d) o) := by
  let c := Tape.stream xs
  let x := MenuControl.State.readMenu (MenuControl.input d) c w 0 0 o
  have t := runs x (pack x) rfl (MenuControl.time xs 0 d)
  have m := MenuControl.menus xs 0 w d [] o ok
  simp only [List.append_nil,Nat.zero_add] at m
  unfold x c at t
  rw [m] at t
  have last (n : Nat) (s : Config) : run rule (n+1) s = tick rule (run rule n s) := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => exact ih _
  dsimp only
  rw [last]
  exact congrArg (tick rule) (show _ = _ from t)

theorem exact_row (u b : Nat) (r : Part k p) (o : Word) (h : b+entries r.menus ≤ u) :
    let c := Tape.stream (MenuControl.items u b r)
    let x := boot (MenuControl.input r.menus) c (indexWidth u) (MenuControl.push r.labels.toList o)
    let t := MenuControl.duration u b r
    run rule t x = terminal c (indexWidth u) k
        (MenuControl.push (Tape.render u (build b) r).block.out.bits o) ∧
    ∀ n, (run rule n x).cpu.mode = .done ↔ t ≤ n := by
  constructor
  · have fit : b+(ActionBits.store r.menus).length ≤ u := by rw [Tags.count]; exact h
    dsimp only [MenuControl.duration,MenuControl.items]
    rw [complete _ _ _ _ (Tape.widths u b _ fit),MenuControl.exact_bits,Tape.render_eq _ _ _ h]
    simp only [Tags.render,MenuControl.push_append]
  · intro n
    exact (observation _ _ (runs (MenuControl.initial u b r o)
      (pack (MenuControl.initial u b r o)) rfl n)).trans (MenuControl.first u b r o h n)

end ATL.Encoding.Listed.Forward.Stack
