import ATL.Complexity.FoldState

/-! No early termination on an absorbing accumulator. The last carry
stops on overflow, with the final value already in the control. -/
namespace ATL.Complexity.FoldCall
open DecisionLink TickPath FoldState

variable {n m a : Nat} (M : Machine n a) (N : Machine m a)
  (op : Bool → Bool → Bool) (z : Bool)

def From (acc : Bool) (i : Int) (s : Tape a) (t : Nat) (b : Bool) (j : Int) (v : Tape a) :=
  ∃ q, Path (machine M N op z) ⟨encode acc (.inl M.start),i,s⟩ t ⟨q,j,v⟩ ∧
    (machine M N op z).answer q = some b

variable {M N} {i j k l : Int} {s v w y : Tape a} {t u r : Nat} {b c last : Bool}

theorem handoff (N : Machine m a) (acc : Bool) (p : Call M i s t b j v) :
    Path (machine M N op z) ⟨encode acc (.inl M.start),i,s⟩ (t+1)
      ⟨encode (op acc b) (.inr N.start),j,v⟩ := by
  obtain ⟨q,h,e⟩ := p
  have x : (machine M N op z).tick ⟨encode acc (.inl q),j,v⟩ =
      ⟨encode (op acc b) (.inr N.start),j,v⟩ := by
    simp [Machine.tick,machine,unpack,e,Motion.offset]
    funext a; split <;> simp_all
  rw [← x]
  exact join (transfer (body M N op z acc) h) (step (by simp [rename,machine,unpack]))

theorem done (acc : Bool) (p : Call M i s t b j v) (q : Call N j v u false k w) :
    From M N op z acc i s (t+1+u) (op acc b) k w := by
  obtain ⟨d,h,e⟩ := q
  exact ⟨_,join (handoff op z N acc p) (transfer (counter M N op z (op acc b)) h),
    by simp [machine,unpack,e]⟩

theorem again (acc : Bool) (p : Call M i s t b j v) (q : Call N j v u true k w)
    (tail : From M N op z (op acc b) k w r last l y) :
    From M N op z acc i s (t+1+u+1+r) last l y := by
  obtain ⟨d,h,e⟩ := q
  obtain ⟨f,g,a⟩ := tail
  have x : (machine M N op z).tick ⟨encode (op acc b) (.inr d),k,w⟩ =
      ⟨encode (op acc b) (.inl M.start),k,w⟩ := by
    simp [Machine.tick,machine,unpack,e,Motion.offset]
    funext a; split <;> simp_all
  rw [← x] at g
  have first := join (handoff op z N acc p) (transfer (counter M N op z (op acc b)) h)
  exact ⟨f,join (join first (step (by simp [rename,machine,unpack,e]))) g,a⟩

end ATL.Complexity.FoldCall
