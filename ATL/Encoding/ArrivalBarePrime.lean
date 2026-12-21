import ATL.Encoding.ArrivalBareSource

/-! The arbitrary suffix is preserved during the capacity computation,
width calculation and address initialization. -/
namespace ATL.Encoding.Listed.Forward.Bare
open Prime

def readyAt (x : GameInput) (v : Word) :=
  done (rows x ++ v) x.atoms.val x.players.val x.states.val (total x)

theorem runPrime (x : GameInput) (v : Word) :
    let a := count (countIn x v)
    Local.run prog (Engine.remaining x) a = readyAt x v ∧
    ∀ n, prog.final (Local.run prog n a).pc = true ↔ Engine.remaining x ≤ n := by
  intro a
  let f := Prime.upper (countOut x v).data
  let g := Prime.lower (Prime.upper (Gauge.sized .target f (total x)).data)
  let y := address (Gauge.seeded g (total x) x.states.val)
  have w : 0 < total x := (Slices.capacity (Slices.view x)).property
  have b : Local.run prog (Census.time x+1) a = target (Gauge.loadWidth f (total x)) := by
    rw [Local.add _ (Census.time _),Local.segment _ _ _ count_step (census x v)]
    rfl
  have c : Local.run prog (Gauge.widthTime (total x)+1) (target (Gauge.loadWidth f (total x))) =
      address (Gauge.seed g (total x) x.states.val) := by
    rw [Local.add _ (Gauge.widthTime _),
      Local.segment _ _ _ target_step (Gauge.width .target f _ w (by decide))]
    rfl
  have p : Local.run prog (Engine.remaining x-1) a = y := by
    rw [Engine.remaining,Nat.add_sub_cancel,Local.add,b,Local.add,c]
    exact Local.segment _ _ _ address_step (Gauge.address _ _ _ (Ticket.start x))
  exact Local.halt prog p rfl rfl rfl

end ATL.Encoding.Listed.Forward.Bare
