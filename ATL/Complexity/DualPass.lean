import ATL.Complexity.IndexReturn

/-! Switch the read ports and the active row bank at return.
The inactive bank is carried unchanged as a memory handle. -/
namespace ATL.Complexity.DualPass
open WordISA IndexMemory IndexBuild WordPath PathEmbedding IndexReturn

inductive State where
  | active (reverse : Bool) (saved : Rows) (z : NextCode.Config)
  | done (g : Store)

def ports (x : IndexKernel.Input) (reverse : Bool) :=
  if reverse then EndpointBanks.swap x else x

def memory (x : IndexKernel.Input) (reverse : Bool) (r : Rows) : Mem :=
  ⟨ports x reverse,r,WordRegion.zero,WordRegion.zero,WordRegion.zero⟩

def enter (x : IndexKernel.Input) (reverse : Bool) (g : Store) : State :=
  let cur := if reverse then g.incoming else g.out
  let other := if reverse then g.out else g.incoming
  .active reverse other ⟨.size,zero,memory x reverse cur⟩

variable (a : Args) (x : IndexKernel.Input)

def tick : State → State
  | .active rev saved z =>
    if (unitCPU a).halt z then
      if rev then .done ⟨saved,z.m.rows⟩
      else enter x true ⟨z.m.rows,saved⟩
    else .active rev saved ((unitCPU a).tick z)
  | .done g => .done g

def machine : Machine State :=
  ⟨tick a x,fun B s => match s with
    | .active _ _ z => (unitCPU a).halt z = false → (unitCPU a).legal B z
    | .done _ => False,fun s => match s with
    | .active .. => false
    | .done _ => true⟩

theorem embed (B : Nat) (rev : Bool) (saved : Rows) :
    Embeds (unitCPU a) (machine a x) B B (State.active rev saved) where
  live _ _ := rfl
  legal _ _ ok := fun _ => ok
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

def exit (rev : Bool) (saved r : Rows) :=
  if rev then State.done ⟨saved,r⟩ else enter x true ⟨r,saved⟩

theorem direction {B : Nat} (rev : Bool) (saved r t : Rows) (one : 1 ≤ B)
    (room : a.n ≤ B)
    (p : Path (IndexKernel.machine (ports x rev) a.e) B ⟨.reset a.n,r⟩
      (IndexPasses.ticks a.n a.e) ⟨.done,t⟩) :
    ∃ d ≤ 2*IndexPasses.ticks a.n a.e+2,
      Path (machine a x) B (.active rev saved ⟨.size,zero,memory x rev r⟩)
        d (exit x rev saved t) := by
  obtain ⟨n,k,g,_,h⟩ := IndexReturn.path a (memory x rev r) p one zero
  have v := liftPath (embed a x B rev saved) h
  refine ⟨n+1+1,by omega,.step rfl (fun _ => ⟨room,Nat.zero_le _,room⟩)
    (join (m := 1) v (.step rfl (by intro l; contradiction) ?_))⟩
  cases rev <;> exact .refl _

end ATL.Complexity.DualPass
