import ATL.Encoding.ArrivalPrimeCalls

/-! The only inputs are the three unary signature fields and the row
suffix. The second width uses exactly the count returned by the scan. -/
namespace ATL.Encoding.Listed.Forward.Prime
open Stack Slices Wire.Pull.Header

def initial (i : Word) (p k : Nat) : Bank Word :=
  { uniform [] with right := i, player := unary k, usedPlayer := unary p }

def boot (i : Word) (p k q : Nat) := source (Gauge.loadWidth (initial i p k) q)

def start (x : GameInput) :=
  boot (Census.suffix x) x.atoms.val x.players.val x.states.val

def total (x : GameInput) := (capacity (view x)).val

def base (x : GameInput) := upper (Census.target x).data

def third (x : GameInput) := target (Gauge.loadWidth (base x) (total x))

def frame (x : GameInput) :=
  lower (upper (Gauge.sized .target (base x) (total x)).data)

def fourth (x : GameInput) := address (Gauge.seed (frame x) (total x) x.states.val)

theorem readWidth (x : GameInput) :
    Local.run prog (Gauge.widthTime x.states.val+1) (start x) = count (Census.start x) := by
  rw [Local.add _ (Gauge.widthTime _),start,boot,
    Local.segment _ _ _ source_step (Gauge.width .source _ _ x.states.property (by decide))]
  rfl

theorem measure (x : GameInput) :
    Local.run prog (Census.time x+1) (count (Census.start x)) = third x := by
  rw [Local.add _ (Census.time _),Local.segment _ _ _ count_step (Census.execution x)]
  rfl

theorem targetWidth (x : GameInput) :
    Local.run prog (Gauge.widthTime (total x)+1) (third x) = fourth x := by
  have pos : 0 < total x := (capacity (view x)).property
  rw [Local.add _ (Gauge.widthTime _),third,
    Local.segment _ _ _ target_step (Gauge.width .target _ _ pos (by decide))]
  rfl

def done (i : Word) (p k q u : Nat) : Local.State PC :=
  ⟨.done,{ initial i p k with
    menu := unary q, width := unary (indexWidth q), hits := unary (indexWidth u),
    bits := unary u, action := Tags.field u (build q) }⟩

def ready (x : GameInput) :=
  done (Census.suffix x) x.atoms.val x.players.val x.states.val (total x)

def before (x : GameInput) :=
  address (Gauge.seeded (frame x) (total x) x.states.val)

theorem seed (x : GameInput) :
    Local.run prog (Gauge.addressTime (total x) x.states.val) (fourth x) = before x :=
  Local.segment _ _ _ address_step (Gauge.address _ _ _ (Ticket.start x))

theorem release (x : GameInput) : Local.step prog (before x) = ready x := rfl

end ATL.Encoding.Listed.Forward.Prime
