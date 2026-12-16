import ATL.Complexity.EndpointMachine

/-! Charge a dispatch, both inner paths and their exits. The output
cursor is independent of every unused slot and stack cell. -/
namespace ATL.Complexity.EndpointStep
open WordPath EndpointDirectory EndpointPair PrefixMachine EndpointMachine ActiveMenus
open RankStream ProposalStream
variable {k q p B : Nat}

def time (xs : List Entry) := xs.length+(cost xs+1)+3

theorem bound (xs : List Entry) : time xs ≤ 10*volume xs := by
  have := PrefixMachine.linear xs
  have := RankStream.linear xs
  have := size xs
  unfold time
  omega

variable (d : Data q p) (a : Fin k → Bool) (P : Fin q → Bool)
  (m : Nat) (s : Fin q) (b : Nat) (c : Cursor)
local notation "U" => config d a P s m b

theorem row (xs : List Entry) (v : PrefixRow.Valid U c B xs) :
    let rs := (ProposalStream.run a xs).rows
    Path (writer d a P m) B (.load s.val b c) (time xs)
      (.load (s.val+1) (b+width (mask a) xs)
        (fill m c (rs.map fun i => (s.val,b+i))
          (GuardedRead.edges (P s) s b rs d.targets[s.val]))) := by
  have st := v.bd.states
  have off : b+(U).row.ys.size ≤ B := v.bd.offset
  have banks : 2*m ≤ B := v.bd.banks
  have vol := v.aligned
  have lim : volume xs ≤ B := by omega
  have l := (widthBound (U).mask xs).2
  have w := widths d a P m s b c
    (PrefixWidth.path U v.bd xs v.fit (Nat.le_of_eq v.depth) lim)
  obtain ⟨_,h,_⟩ := PrefixRow.path U c xs v
  have z := walks d a P m s b (width (U).mask xs) h
  simp only [time,ProposalStream.run,(measured ..).1,List.append_nil]
  rw [show xs.length+(cost xs+1)+3 = xs.length+((cost xs+1)+1+1)+1 by omega]
  refine .step rfl ⟨Nat.le_of_lt s.isLt,st,by omega,v.top,by omega⟩ ?_
  simp only [writer,EndpointMachine.tick,dif_pos s.isLt,Fin.eta]
  refine join w (.step rfl ?_ ?_)
  · have depth := v.bd.depth
    have e := v.depth
    refine ⟨depth,by dsimp; omega,by dsimp; omega,?_⟩
    simp [PrefixWidth.scan,e]
  · dsimp only
    rw [EndpointMachine.tick,if_pos (show (PrefixWidth.scan U).halt _ = true by
      simp [PrefixWidth.scan,v.depth])]
    refine join (n := cost xs+1) (m := 1) z (.step rfl ?_ ?_)
    · dsimp only
      simp only [EndpointMachine.legal,machine,if_true]
      exact ⟨Nat.le_trans s.isLt st,by omega⟩
    · dsimp only
      simp only [EndpointMachine.tick,machine,if_true]
      simp only [EndpointLeaf.writes,Nat.zero_add]
      exact .refl _

end ATL.Complexity.EndpointStep
