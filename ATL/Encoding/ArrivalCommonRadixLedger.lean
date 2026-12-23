import ATL.Encoding.ArrivalCommonRadixRow

/-! Compare the two row machines without pretending the precomputed
command stream is free. The payload loop, cleanup, copying and reversal
cancel. Only input lengths and operand preparation remain. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow

def lower : Command → Stream.Command
  | .copy b => .copy b
  | .cell r => .cell (Setup.target r.p)

def setup : Command → Nat
  | .copy _ => 0
  | .cell r => Setup.prepare r.p

theorem pair_length (a g : Word) (h : a.length = g.length) :
    (Stream.pairs a g).length = 3*a.length+1 := by
  induction a generalizing g with
  | nil => cases g <;> first | rfl | simp at h
  | cons x a ih =>
    cases g with
    | nil => simp at h
    | cons y g => rw [Stream.pairs,List.length_cons,List.length_cons,List.length_cons,
        ih _ (by simpa using h),List.length_cons]; omega

theorem frame_length (v : Word) : (frame v).length = 2*v.length+1 := by
  induction v <;> simp [frame, *] <;> omega

theorem same (c : Command) : Stream.bits (lower c) = bits c := by cases c <;> rfl

theorem delta (c : Command) :
    cost c + (Stream.code (lower c)).length =
      Stream.cost (lower c) + (code c).length + setup c := by
  cases c with
  | copy b => rfl
  | cell r =>
    let p := Setup.target r.p
    have e : (Stream.code (.cell p)).length = Stream.loading p := by
      rw [Stream.code,List.length_cons,putHeader_length,putHeader_length,
        pair_length _ _ (by simp [Stride.length]),Stride.length,Stream.loading]
      omega
    have g : (code (.cell r)).length = loading r.p := by
      rw [code,List.length_cons,putHeader_length,frame_length,List.length_reverse,loading]
    rw [lower,e,g,cost,Stream.cost,setup,Setup.steps]
    change loading r.p + (Setup.prepare r.p + Stride.time p.blocks p.span p.bits) +
      Stream.clearing p + Stream.loading p = Stream.loading p +
        Stride.time p.blocks p.span p.bits + Stream.clearing p + loading r.p + Setup.prepare r.p
    omega

theorem ledger (cs : List Command) :
    steps cs + ((cs.map lower).flatMap Stream.code).length =
      Stream.steps (cs.map lower) + (cs.flatMap code).length + (cs.map setup).sum := by
  have e : total cs + ((cs.map lower).flatMap Stream.code).length =
      Stream.total (cs.map lower) + (cs.flatMap code).length + (cs.map setup).sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [total,List.map_cons,List.sum_cons,← total,List.map_cons,List.flatMap_cons,
        List.length_append,Stream.total,List.map_cons,List.sum_cons,← Stream.total,
        List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      have := delta c
      omega
  have h : (cs.map lower).flatMap Stream.bits = cs.flatMap bits := by
    simp only [List.flatMap_map,same]
  rw [steps,Stream.steps,h]
  omega

variable (x : GameInput) (s : State x)

theorem lower_row : (commands x s).map lower = Stream.commands x s := by
  have lit (v : Word) : (literal v).map lower = Stream.literal v := by
    rw [literal,List.map_map]; rfl
  have req (a : Player x) (i : Act x s a) :
      lower (.cell (request x s a i)) = .cell (Stride.plan x s a i) := by
    simp only [lower,request,Setup.target_eq]
  have sh : (shared x s).map lower = Stream.shared x s := by
    unfold shared Stream.shared
    cases choose x s <;> simp only [List.map_cons,List.map_nil,req]
    rfl
  have m (a : Player x) : (menu x s a).map lower = Stream.menu x s a := by
    unfold menu Stream.menu
    split
    · rfl
    · simp only [List.map_append,lit,List.map_map,Function.comp_def,req]
  rw [commands,List.map_append,lit,List.map_append,sh,List.map_flatMap,Stream.commands]
  simp only [m]

theorem row_difference :
    2*steps (commands x s) + 2*((Stream.commands x s).flatMap Stream.code).length =
      2*Stream.steps (Stream.commands x s) + 2*((commands x s).flatMap code).length +
        2*((commands x s).map setup).sum := by
  have h := ledger (commands x s)
  rw [lower_row] at h
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.RadixRow
