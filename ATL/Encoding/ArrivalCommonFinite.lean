import ATL.Encoding.ArrivalCommonStress

/-! Explicit finite covers for the control states and pending tape
operations. Coverage uses list membership without a decidable equality
requirement or any assumption about input lengths. No enumeration is
evaluated by the transducer. -/
namespace ATL.Encoding.Listed.Forward.Common.Pipeline.Finite
open Stack

class Cover (α : Type) where
  all : List α
  mem : ∀ x, x ∈ all

def applyAll (fs : List (α → β)) [Cover α] : List β :=
  fs.flatMap fun f => Cover.all.map f

theorem apply_mem [Cover α] {fs : List (α → β)} {f : α → β}
    (h : f ∈ fs) (a : α) : f a ∈ applyAll fs :=
  List.mem_flatMap.mpr ⟨f,h,List.mem_map.mpr ⟨a,Cover.mem _,rfl⟩⟩

theorem unary_mem [Cover α] (f : α → β) (a : α) : f a ∈ Cover.all.map f :=
  List.mem_map.mpr ⟨a,Cover.mem _,rfl⟩

noncomputable instance : Cover Bool := ⟨[true,false],by intro x; cases x <;> simp⟩

noncomputable instance [Cover α] : Cover (Option α) :=
  ⟨none :: Cover.all.map some,by
    intro x; cases x with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons_of_mem _ (unary_mem some a)⟩

noncomputable instance : Cover Op := ⟨[.keep,.pop,.push true,.push false],by
  intro x; cases x with
  | push b => cases b <;> simp
  | _ => simp⟩

noncomputable instance : Cover Mode := ⟨[.load,.ask,.header,.body,.tag,.reset,.rewind,.finish,
    .turn,.count,.send,.done,.fault],by intro x; cases x <;> simp⟩

noncomputable instance : Cover CPU := ⟨applyAll (Cover.all.map CPU.mk),by
  rintro ⟨m,f⟩; exact apply_mem (unary_mem CPU.mk m) f⟩

noncomputable instance : Cover Scanner.Job := ⟨applyAll (Cover.all.map Scanner.Job.mk),by
  rintro ⟨a,b⟩; exact apply_mem (unary_mem Scanner.Job.mk a) b⟩

noncomputable instance : Cover Gauge.PC := ⟨[.skip,.loop,.reverse,.carry,.back,.restore,.first,.emit,
  .done,.fault],by intro x; cases x <;> simp⟩

noncomputable instance : Cover Layer.PC := ⟨[.flip,.next,.choose,.record,.grow,.length,.code,.payload,
  .rewind,.clear,.erase,.swap,.done,.fault],by intro x; cases x <;> simp⟩

noncomputable instance : Cover Ticket.PC := ⟨[.header,.payload,.write,.carry,.restore,.turn,.done,.fault],
  by intro x; cases x <;> simp⟩

noncomputable instance : Cover Preamble.PC := ⟨[.capacity,.keys,.flip,.pad,.restore,.point,.zero,
  .next,.write,.carry,.back,.erase,.done,.fault],by intro x; cases x <;> simp⟩

noncomputable instance : Cover Gate.Phase := ⟨[.check,.seek,.copy,.write true,.write false,.engine,.reject],by
  intro x; cases x with
  | write b => cases b <;> simp
  | _ => simp⟩

end ATL.Encoding.Listed.Forward.Common.Pipeline.Finite
