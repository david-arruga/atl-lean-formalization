import ATL.Complexity.ATSReplayRawRun

/-! Any successful input contains both full masks. They pay for
the generated powers, uniformly in the degree. Hence a linear
timeout preserves all successful decodes. -/
namespace ATL.Complexity.ATSOracleTape.Raw
open Encoding ATSStack

theorem good (d : Nat) (u : Word) (x : Packet) (h : read (d+1) u = some x) :
    Done ((program d).initial u) (16*(u.length+1)) (some x) := by
  have l := (fits h).1
  simp only [read,bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨n,v⟩,e,⟨w,y⟩,a,b⟩ := h
  dsimp only at a b
  have t := payload_done d n v
  simp only [a,Option.bind_some,b] at t
  have len : x.word.length = n := by
    have r := (slice_ok a).1
    simp only [masks,bind,Option.bind_eq_some_iff] at b
    obtain ⟨⟨m,s⟩,_,⟨z,c⟩,_,g⟩ := b
    split at g
    · cases g; exact r
    · contradiction
  rw [len] at l
  have p := header_path d 0 n v
  rw [← (readHeader_iff ..).mp e,Nat.zero_add] at p
  exact t.before ((Program.Path.step (boot d u)).trans p) (by omega)

end ATL.Complexity.ATSOracleTape.Raw
