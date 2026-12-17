import ATL.Complexity.SATSlotLogic

/-! Inspect a retained variant and route to its operand. For a
continuation the original temporal formula itself is the operand. -/
namespace ATL.Complexity.SATSlotRead
open Encoding SATCanvas SATSite SATLocalRead SATSlotSite SATVirtual SATIntervals
open SATQueryLogic SATQueryTape SATReadRows DecisionLink

def flag (k : Kind) : Machine 3 space where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z :=
    let cell := (TrackProduct.read 16 SATStamp.size z).2
    let hit := SATPins.decode (TrackProduct.read 16 SATFlags.space
      (SATLayout.exchange cell)).1 (SATStamp.index k)
    ⟨if hit then 1 else 2,z,.stay⟩

def enabled (g : Bool) : Proc := combine (fun b t => b && (g || t))
  ⟨_,flag (kind g)⟩ (tag nextTag)
def readBody (g : Bool) := if g then here .plain else visit false

variable (x : FormulaInput) (a : Ink) (i : Nat) (g : Bool)
local notation "B" => List.length (encodeFormula x)

theorem retained_bit (k : Kind) :
    Tests ⟨_,flag k⟩ i (home x a) (rowAt (output x) i k) 1 := by
  rw [home,SATQueryTape.clean]
  have v := InputCursor.unchanged (M := flag k) (s := board (output x) a)
    (i := i) (p := 0) (q := if rowAt (output x) i k then 1 else 2) (m := .stay)
    rfl rfl (by simp only [flag,board,TrackProduct.tape,TrackProduct.unpack,rowAt]; rfl)
  rw [Motion.offset,Int.add_zero] at v
  exact ⟨1,Nat.le_refl _,_,v,by cases rowAt (output x) i k <;> rfl⟩

theorem detect (m : Mark x i) :
    Tests (enabled g) i (home x a) (active x i g) (1+price B) := by
  obtain ⟨f,t⟩ := atMark m
  rw [active,t.word]
  exact (retained_bit x a i (kind g)).combine (fun b z => b && (g || z))
    (header a t nextTag rfl)

theorem request (pos : 0 < x.players) (h : active x i g = true) :
    Tests (here (kind g)) i (home x a) (has x a (word x i g)) (price B) := by
  obtain ⟨m,l⟩ := legal x i g h
  obtain ⟨f,t⟩ := atMark (marked x i m)
  rw [t.word] at l
  simp only [word,key,t.word]
  exact query a pos t _ l

theorem result (pos : 0 < x.players) (h : active x i g = true) :
    Tests (readBody g) i (home x a)
      (has x a (SATVoteSlots.body x.players (word x i g))) (price B) := by
  obtain ⟨c,f,e,_,t,gap⟩ := site x i g h
  rw [e,show SATVoteSlots.body x.players (payload (.next c f)) = payload f from
    (SATVoteSlots.fields (c,f)).2]
  cases g with
  | false => exact SATLocalRead.child a pos (marked x i (legal x i false h).1) gap false t
  | true => exact query a pos t .plain (by unfold kinds; split <;> simp)

end ATL.Complexity.SATSlotRead
