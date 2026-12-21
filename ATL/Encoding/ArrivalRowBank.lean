import ATL.Encoding.ArrivalTicketTranslation

/-! Twenty stacks for one row. The additional stacks hold labels,
the next identifier, a menu copy, the fixed width and the output.
Wiring acts on observations and commands, never on live words. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Stack

structure Deck (α : Type) where
  core : Bank α
  labels : α
  address : α
  copy : α
  field : α
  result : α
  deriving Repr, DecidableEq

def read (d : Deck Word) : Deck (Option Bool) :=
  ⟨top d.core,d.labels.head?,d.address.head?,d.copy.head?,d.field.head?,d.result.head?⟩

def issue (d : Deck Word) (a : Deck Op) : Deck Word :=
  ⟨applyOps d.core a.core,update a.labels d.labels,update a.address d.address,
    update a.copy d.copy,update a.field d.field,update a.result d.result⟩

def liftCore (a : Bank Op) : Deck Op := ⟨a,.keep,.keep,.keep,.keep,.keep⟩

def waitOp := liftCore idle

def tagWire (s : Deck α) : Deck α :=
  { s with core := { s.core with width := s.address }, address := s.core.width }

def menuWire (s : Deck α) : Deck α :=
  { s with
    core := { s.core with menu := s.copy, width := s.field, out := s.result },
    copy := s.core.menu, field := s.core.width, result := s.core.out }

theorem tag_local (d : Deck Word) (a : Deck Op) :
    read (tagWire d) = tagWire (read d) ∧
    issue (tagWire d) (tagWire a) = tagWire (issue d a) ∧ tagWire (tagWire d) = d :=
  ⟨rfl,rfl,rfl⟩

theorem menu_local (d : Deck Word) (a : Deck Op) :
    read (menuWire d) = menuWire (read d) ∧
    issue (menuWire d) (menuWire a) = menuWire (issue d a) ∧ menuWire (menuWire d) = d :=
  ⟨rfl,rfl,rfl⟩

end ATL.Encoding.Listed.Forward.RowMachine
