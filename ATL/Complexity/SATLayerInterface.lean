import ATL.Complexity.SATLayerSeed

/-! A cellwise involution exposes the initial workspace under a blank
track and preserves the exact transition count in both directions. -/
namespace ATL.Complexity.SATLayerInterface
open Encoding SATLayerTape SATBankTape SATLive SATTableCounter SATChoices
open DecisionLink DecisionSeq TypeElimination.Voting
open SATLayerSeed (seed)
open SATLayerResult (W sheet)
open SATPairLayout (image)

def wire (z : Symbol W) :=
  let p := TrackProduct.read SATCanvas.space SATLayerTape.width z
  if TrackProduct.pack p.1 p.2 = z then (TrackProduct.overlay seed).put p.1 p.2 else z

theorem packed (a : Symbol SATCanvas.space) (b : Symbol SATLayerTape.width) :
    wire (TrackProduct.pack a b) = (TrackProduct.overlay seed).put a b := by
  simp only [wire,TrackProduct.unpack,if_true]

theorem inverse (z : Symbol W) : wire (wire z) = z := by
  generalize eq : TrackProduct.read SATCanvas.space SATLayerTape.width z = p
  by_cases h : TrackProduct.pack p.1 p.2 = z
  · rw [← h,packed]
    simp only [TrackProduct.overlay,packed,TrackProduct.twice]
  · have no : wire z = z := by simp [wire,eq,h]
    rw [no,no]

def clean (s : Sheet) := sheet s (fun _ => .blank)
def machine := SATPairLayout.relabel wire SATLayerCheck.machine

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word) (o h : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)
variable (p d : Word) (i : Fin (rows x v).length)
local notation "R" => List.length (rows x v)
local notation "a" => atRow x p v d
local notation "L" => SATLayerCell.bits x e v

theorem reset : image wire (sheet a (SATLayerBoundary.blank x v)) = clean a := by
  rw [← SATLayerSeed.initial x v p d]
  exact Eq.trans (funext fun j => packed (a j) (seed (a j))) (TrackProduct.clean seed a)

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2)
    (cur : SATLiveChecks.Current x v d p i) :
    ∃ t ≤ SATLayerCheck.budget B v.length, Call machine o (clean a) t
      (Eventuality.hasWitness x.tree e (rows x v) i) o (clean a) := by
  obtain ⟨_,le,z⟩ := SATLayerCheck.call x e v o p d i pos reach atO cur
  have work := SATPairLayout.call wire inverse z
  rw [reset] at work
  exact ⟨_,le,work⟩

end ATL.Complexity.SATLayerInterface
