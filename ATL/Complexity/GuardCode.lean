import ATL.Complexity.StrategicJob

/-! Only strong until reads a guard. Its live reference selects a
completed row in the flat truth bank, once per source state. -/
namespace ATL.Complexity.GuardCode
open WordISA WordPath
open StrategicJob (Mode)
inductive PC where
  | slot | reference | base | address | bit | keep | done

def code : PC → Ins PC
  | .slot => .calc .i .sub .top .one .reference
  | .reference => .load .u .ids (.reg .i) .base
  | .base => .calc .u .mul (.reg .u) .q .address
  | .address => .calc .u .add (.reg .u) .row .bit
  | .bit => .load .v .bits (.reg .u) .done
  | .keep => .calc .v .add .one .zero .done
  | .done => .stop

variable {q B N : Nat} (s : RegionProgram.State) (i : Fin q)
def cpu := WordISA.machine ⟨0,0,q,s.mem.top,i.val⟩ code
def memory : Mem := ⟨⟨WordRegion.zero,WordRegion.zero⟩,WordRegion.blank,
  s.mem.ids,s.mem.bits,WordRegion.zero⟩
def init (mode : Mode) : State PC :=
  ⟨match mode with | some false => .slot | _ => .keep, zero, memory s⟩

def Ready (q N : Nat) (s : RegionProgram.State) (mode : Mode) :=
  mode = some false → NextInterface.Live q s N

theorem path (mode : Mode) (h : Ready q N s mode) (l : N*q+N < B) :
    ∃ n ≤ 5, ∃ f, Path (cpu s i) B (init s mode) n ⟨.done,f,memory s⟩ ∧
      (f.v == 1) = StrategicJob.guard q s mode i := by
  have one : 1 ≤ B := by omega
  have yes : Path (cpu s i) B ⟨.keep,zero,memory s⟩ 1
      ⟨.done,{zero with v := 1},memory s⟩ :=
    .step rfl ⟨one,Nat.zero_le _,one⟩ (.refl _)
  rcases mode with _ | (_ | _)
  · exact ⟨1,by decide,_,yes,rfl⟩
  · obtain ⟨r,d,p,j,b⟩ := h rfl
    have a := Nat.mul_le_mul_right q j
    have c := Nat.mul_le_mul_right q (Nat.le_of_lt r)
    rw [Nat.succ_mul] at a
    have t := i.isLt
    let x := s.mem.ids (s.mem.top-1)*q+i.val
    have xs : x < s.row*q := by unfold x; omega
    have bit := b x xs
    have top : s.mem.top-1 ≤ B := by omega
    have ref : s.mem.ids (s.mem.top-1) ≤ B := by omega
    have base : s.mem.ids (s.mem.top-1)*q ≤ B := by omega
    have addr : x ≤ B := by omega
    exact ⟨5,by decide,{zero with i := s.mem.top-1,u := x,v := s.mem.bits x},
      .step rfl ⟨show s.mem.top ≤ B by omega,one,top⟩ (.step rfl ⟨top,ref⟩
      (.step rfl ⟨ref,show q ≤ B by omega,base⟩
      (.step rfl ⟨base,show i.val ≤ B by omega,addr⟩
      (.step rfl ⟨addr,Nat.le_trans bit one⟩ (.refl _))))),rfl⟩
  · exact ⟨1,by decide,_,yes,rfl⟩

end ATL.Complexity.GuardCode
