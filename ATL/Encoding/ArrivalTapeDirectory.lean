import ATL.Encoding.ArrivalTapeRow

/-! Composition across rows, charging every cache write and scan. -/
namespace ATL.Encoding.Listed.Forward.Tape
open Tags Wire.Pull.Header Slices
variable {k p : Nat}

def directory (u : Nat) : Counter → List (Part k p) → Result
  | c, [] => ⟨⟨⟨[],0,0⟩,c,0⟩,0,0⟩
  | c, r::rs =>
    let t := render u c r
    let l := directory u t.block.next rs
    ⟨⟨join t.block.out l.block.out,l.block.next,t.block.digits+l.block.digits⟩,
      t.written+l.written,t.visits+l.visits⟩

theorem next (u b : Nat) (r : Part k p) :
    (render u (build b) r).block.next = build (b+entries r.menus) := by
  simp only [render,usingCache,final_counter,Tags.count]

theorem same (u b : Nat) (rs : List (Part k p)) (h : b+volume rs ≤ u) :
    (directory u (build b) rs).block = Tags.rows u (build b) rs := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih =>
    change b + (entries r.menus + volume rs) ≤ u at h
    have e : (render u (build b) r).block = Tags.render u (build b) r :=
      congrArg Result.block (render_eq u b r (by omega))
    have step := next u b r
    rw [e] at step
    rw [directory,Tags.rows]
    simp only [e,step,ih (b+entries r.menus) (by omega)]

theorem aggregate (u b N : Nat) (rs : List (Part k p)) (h : b+volume rs ≤ u)
    (ch : ∀ r ∈ rs, choices r.menus ≤ N) (wi : indexWidth u ≤ N) :
    let t := directory u (build b) rs
    t.written ≤ volume rs*(4*N) ∧ t.visits ≤ volume rs*(6*N*N) := by
  induction rs generalizing b with
  | nil => simp [directory,volume]
  | cons r rs ih =>
    have v : volume (r::rs) = entries r.menus + volume rs := rfl
    rw [v] at h
    obtain ⟨a,c⟩ := row_limits u b N r (by omega) (ch r (by simp)) wi
    obtain ⟨d,f⟩ := ih (b+entries r.menus) (by omega) (fun s hs => ch s (List.mem_cons_of_mem _ hs))
    rw [directory,v]
    simp only [next,Nat.add_mul]
    exact ⟨Nat.add_le_add a d,Nat.add_le_add c f⟩

theorem valid (x : GameInput) :
    let t := directory (capacity (view x)).val (build x.states.val) (parts x)
    t.written ≤ 4*(encodeGame x).length^2 ∧ t.visits ≤ 6*(encodeGame x).length^3 := by
  have fit (r) (h : r ∈ parts x) : choices r.menus ≤ (encodeGame x).length := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    have e := Direct.choices_fit x s
    simp only [choices,arity] at e
    exact e
  have wi : indexWidth (capacity (view x)).val ≤ (encodeGame x).length := by
    rw [capacity_eq,states]
    have := GameBounds.joint x
    have := Nat.log2_le_self (x.states.val+x.game.transitionCount-1)
    unfold indexWidth
    omega
  have h := aggregate _ x.states.val _ (parts x) (Nat.le_refl _) fit wi
  have v : volume (parts x) = x.game.transitionCount := by
    simp only [volume,parts,List.map_map,Function.comp_def,strip,GameBounds.count_eq]
  rw [v] at h
  have f := (GameBounds.decoded (decodeGame_encode x)).transitions
  rw [capacity_eq,states,Nat.pow_succ _ 2,Nat.pow_two,← Nat.mul_assoc 4,← Nat.mul_assoc 6,← Nat.mul_assoc 6]
  exact ⟨Nat.le_trans h.1 (by rw [Nat.mul_comm x.game.transitionCount]; exact Nat.mul_le_mul_left _ f),
    Nat.le_trans h.2 (by rw [Nat.mul_comm x.game.transitionCount]; exact Nat.mul_le_mul_left _ f)⟩

end ATL.Encoding.Listed.Forward.Tape
