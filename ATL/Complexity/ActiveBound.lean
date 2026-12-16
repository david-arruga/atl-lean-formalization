import ATL.Complexity.ATLBound

/-! A constant uniform even in the player set and the proposition alphabet.
The input exposes exactly the indexed rows, labels and formula image. -/
namespace ATL.Complexity.ActiveBound
open Encoding WordPath PathEmbedding SharedTable ATLBound
open PrefixImage (Image Represents)
open IndexMemory (Bank)
open ActiveMachine
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
variable (c : MenuCache.Cache) (labels : Bank) (b : Image)
  (u : IndexKernel.Input) (ids bits out : Bank)
local notation "X" => ActiveSchedule.Input.mk (k := K) (p := P)
  (Dense.targets (dense x)) c labels b u
local notation "B" => LabelSchedule.limit K Q P M b.size
local notation "L" => FetchMachine.limit K Q P M b.size

def Query (time : Nat) :=
  Solves x f (machine X out) (start ids bits) (B) (run X out ids bits) out time

theorem solve (ok : MenuCache.Valid x c) (rep : Represents b f)
    (lab : LabelBank.Holds (spec x).labels labels) :
    Query x f c labels b u ids bits out (477*M*N) := by
  obtain ⟨t,m⟩ := c
  have eq : m = M := ok.1
  subst m
  have len := rep.1.trans (Instructions.code_length f)
  obtain ⟨n,k,r,_,now,st,bitsOk⟩ := LabelRoot.paired x t u b labels ids bits f ok.2 rep lab
  have a := liftPath (evaluation out (dense x) ⟨t,M⟩ labels b u) now
  have room : N*Q+N+1 ≤ L := by
    unfold FetchMachine.limit NextScheduler.bound
    rw [len]
    omega
  obtain ⟨g,w,p,l,o⟩ := RootProjection.path Q r out st bitsOk room
  have big : L ≤ B := Nat.le_add_right ..
  have endPath := liftPath (projection (ActiveSchedule.Input.mk (k := K) (p := P)
    (dense x).targets ⟨t,M⟩ labels b u) out big) p
  have path := join a (.step rfl (show (N) ≤ B by omega) endPath)
  rw [SparseEval.agree] at l
  apply certify x f path rfl _ (region x f l o)
  · intro fuel h
    rw [run,start,stops path rfl h]
    rfl
  · have := FetchAnswer.upper x f
    unfold FetchQuery.budget at this
    omega

theorem linear :
    ∃ C : Nat, 0 < C ∧ ∀ (y : GameInput) (g : InputFormula y.players.val y.atoms.val)
      (cache : MenuCache.Cache) (bank : Bank) (image : Image),
      MenuCache.Valid y cache → LabelBank.Holds (spec y).labels bank → Represents image g →
      ∀ (a : IndexKernel.Input) (i j o : Bank),
        Query y g cache bank image a i j o (C*y.game.transitionCount*g.decode.nodeCount) :=
  ⟨477,by decide,fun y g cache bank image h l r a i j o =>
    solve y g cache bank image a i j o h r l⟩

end ATL.Complexity.ActiveBound
