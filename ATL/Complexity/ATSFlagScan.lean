import ATL.Complexity.ATSPrintIndexVisits

/-! A flag per candidate, before converting a successful visit to
an address. Every list uses a one tag before each member and a zero
tag at its end. At the leaves the one tag precedes a single bit. -/
namespace ATL.Complexity.ATSFlagScan
open Encoding ATSPrintIndex

structure Row where
  labels : Word
  menus : List (List Word)

def pack {α : Type} (f : α → Word) (xs : List α) :=
  xs.flatMap (fun x => true :: f x) ++ [false]

def flags (w : Word) := pack (fun b => [b]) w
def menu (m : List Word) := pack flags m
def row (x : Row) := flags x.labels ++ pack menu x.menus
def bits (rows : List Row) := pack row rows

def showAction (w : Word) := Flat.visit id w 0 ++ Flat.lastAction
def showMenu (m : List Word) := m.flatMap showAction ++ Flat.sep
def showRow (x : Row) :=
  x.labels.flatMap Flat.label ++ (Flat.sep ++ (x.menus.flatMap showMenu ++ [false]))
def render (rows : List Row) := false :: rows.flatMap showRow

theorem pack_cons {α : Type} (f : α → Word) (x : α) (xs : List α) :
    pack f (x :: xs) = true :: (f x ++ pack f xs) := by
  simp only [pack,List.flatMap_cons,List.cons_append,List.append_assoc]

end ATL.Complexity.ATSFlagScan
