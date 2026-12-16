import ATL.Complexity.RowPrograms

/-! A complete source row including all four program returns. -/
namespace ATL.Complexity.RowStep
open EndpointDirectory EndpointPair WordPath RowWriter PathEmbedding
open StrategicJob (Mode)
open PrefixMachine (Stack)
variable {k q p : Nat} (d : Data q p) (a : Fin k → Bool)
  (s : RegionProgram.State) (mode : Mode) (m : Nat)
local notation "W" => machine d a s mode m
variable (i : Fin q) (b : Nat) (c : Cursor) (t : Stack) {B : Nat}
open ActiveMenus ProposalStream RankStream
local notation "P" => StrategicJob.guard q s mode
local notation "U" => config d a P i m b

theorem path {N : Nat} (h : GuardCode.Ready q N s mode) (lim : N*q+N < B)
    (l : 8*m+k ≤ B) (xs : List Entry) (v : PrefixRow.Valid U c (8*m+k) xs) :
    let rs := (ProposalStream.run a xs).rows
    ∃ n ≤ 108*volume xs, ∃ t', Path W B (.load i.val b c t) n
      (.load (i.val+1) (b+width (mask a) xs)
        (fill m c (rs.map fun j => (i.val,b+j))
          (GuardedRead.edges (P i) i b rs d.targets[i.val])) t') := by
  have st := v.bd.states
  have off : b+(U).row.ys.size ≤ 8*m+k := v.bd.offset
  have vol := v.aligned
  have wid := (widthBound (U).mask xs).2
  have sm := size xs
  have pos := positive xs
  obtain ⟨g,hg,f,p,e⟩ := GuardCode.path s i mode h lim
  obtain ⟨r,hr,y,w,j⟩ := RowPrograms.width U c xs v
  obtain ⟨z,hz,u,o,qw⟩ := RowPrograms.walk U c xs v t
  have pg := liftPath (RowCalls.read d a s mode m i b c t) p
  have pw := liftPath (RowCalls.width d a s mode m i b c t (P i) l) w
  have pt := liftPath (RowCalls.walk d a s mode m i b (width (U).mask xs) (P i) l) qw
  let sink := EndpointLeaf.scatter (U).row ⟨c,0⟩ (RankStream.ranks (U).mask xs 0)
  have pe := liftPath (RowCalls.exit d a s mode m i b sink.c.left (B := B))
    (RowExit.path (w := width (U).mask xs) (WalkCode.memory U u sink)
      (by have := i.isLt; omega) (by omega))
  simp only [ProposalStream.run,(measured ..).1,List.append_nil]
  refine ⟨g+(r+(z+(2+1+1)+1)+1)+1,by omega,u,.step rfl
    ⟨Nat.le_of_lt i.isLt,by omega,by omega,v.top,by omega⟩ ?_⟩
  simp only [machine,tick,dif_pos i.isLt,Fin.eta]
  refine join pg (.step rfl (by intro a; contradiction) ?_)
  simp only [tick,GuardCode.cpu,WordISA.machine,GuardCode.code,if_true,e]
  refine join pw (.step rfl ⟨l,by intro a; contradiction⟩ ?_)
  simp only [tick,WidthCode.cpu,WordISA.machine,WidthCode.code,if_true,j]
  refine join pt (.step rfl ⟨l,by intro a; contradiction⟩ ?_)
  refine join (m := 1) pe (.step rfl (by intro a; contradiction) ?_)
  unfold sink
  simp only [tick,WalkCode.memory,EndpointLeaf.writes,Nat.zero_add]
  exact .refl _

end ATL.Complexity.RowStep
