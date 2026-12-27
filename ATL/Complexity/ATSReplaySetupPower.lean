import ATL.Complexity.ATSReplayRawPower

/-! A stack power generator for the two verifier writers. The input
is copied once verbatim and once as unary marks. Two extra marks give
the base. For a positive degree, use the decoder's multiplication
routine and halt on arrival at its mask entry point. Degree zero
writes one mark directly. No packet or oracle is required. -/
namespace ATL.Complexity.ATSOracleTape.Setup
open Encoding ATSStack Raw

def one (e : Nat) : Program (Control (e-1)) Track Bool where
  start := (.boot,Fin.last (e-1))
  answer q := if q.1 = .mask then some true else (Raw.program (e-1)).answer q
  instruction q c :=
    match q.1 with
    | .boot =>
      if e = 0 then ((.mask,q.2),fun | .right => .push true | _ => .stay)
      else ((.header,q.2),fun | .base | .left => .push true | _ => .stay)
    | .header => ((.scale,q.2),fun | .base => .push true | _ => .stay)
    | _ => cmd q c
  input k := match k with
    | .base => some fun _ => true
    | .word => some id
    | _ => none

def Inner : Phase → Prop
  | .scale | .push | .pull | .transfer | .mask => True
  | _ => False

variable {d : Nat}

theorem core_step (x : Frame d) (h : Inner x.control.1) (m : x.control.1 ≠ .mask)
    (z : x.stacks .cert = []) :
    (one (d+1)).tick x = (Raw.program d).tick x ∧
    Inner ((Raw.program d).tick x).control.1 ∧
    ((Raw.program d).tick x).stacks .cert = [] := by
  rcases x with ⟨⟨p,r⟩,s⟩
  change s .cert = [] at z
  change p ≠ .mask at m
  change Inner p at h
  cases p <;> try contradiction
  all_goals
    refine ⟨rfl,?_⟩
    simp only [Program.tick,Raw.program,cmd,edit]
    split <;> simp [Inner,Op.act,z]
  by_cases q : r = 0 <;> simp [q]

theorem mask_exit (x : Frame d) (m : x.control.1 = .mask) (z : x.stacks .cert = []) :
    ((Raw.program d).tick x).control.1 = .reject := by
  rcases x with ⟨⟨p,r⟩,s⟩
  change s .cert = [] at z
  change p = .mask at m
  subst p
  simp only [Program.tick,Raw.program,cmd,tops,z,List.head?_nil]
  cases (s .right).head? <;> rfl

theorem frozen_exit (x : Frame d) (m : x.control.1 = .reject) (t : Nat) :
    ((Raw.program d).runFrom x t).control.1 = .reject := by
  rcases x with ⟨⟨p,r⟩,s⟩
  change p = .reject at m
  subst p
  have e : (Raw.program d).runFrom ⟨(.reject,r),s⟩ t = ⟨(.reject,r),s⟩ := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Program.runFrom,ih]; rfl
  rw [e]

/-- Entry to the mask phase is unique on these paths. In particular
the generator cannot stop at an earlier occurrence of that control. -/
theorem lift_run (x y : Frame d) (t : Nat) (h : Inner x.control.1)
    (z : x.stacks .cert = []) (last : y.control.1 = .mask)
    (p : (Raw.program d).runFrom x t = y) : (one (d+1)).runFrom x t = y := by
  induction t generalizing x with
  | zero => exact p
  | succ t ih =>
    rw [Program.runFrom_step] at p ⊢
    by_cases m : x.control.1 = .mask
    · have e := frozen_exit _ (mask_exit x m z) t
      rw [p,last] at e
      contradiction
    · obtain ⟨e,h',z'⟩ := core_step x h m z
      rw [e]
      exact ih _ h' z' p

end ATL.Complexity.ATSOracleTape.Setup
