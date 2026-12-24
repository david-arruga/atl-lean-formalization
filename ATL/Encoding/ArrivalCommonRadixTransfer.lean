import ATL.Encoding.ArrivalCommonRadixStore

/-! Enter the row control with all six parameters saved. The return
transfers the emitted bits directly to the directory accumulator. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Driver

variable (m a v : Word) (p k b w d r : Nat)

def packTime := 1 + ((r+1) + ((d+1) + ((w+1) + ((w+1) +
  ((b+1) + ((b+1) + ((k+1) + ((k+1) + ((p+1) + (p+1))))))))))

theorem pack :
    Local.run prog (packTime p k b w d r) (ready m a p k b w d (r+1)) =
      wrap (record a p k b w d r) (PrefixRun.st .read m [] [] [] p k b w) := by
  have z : ∀ l : Word, false :: l = putHeader 0 l := fun _ => rfl
  rw [packTime,Local.add prog 1]
  change Local.run prog _ (st .rows m (false::a) [] p k b w d r 0) = _
  rw [z,Local.add,storerows,Nat.zero_add,z,Local.add,storedest,Nat.zero_add,
    z,Local.add,storeaddr,Nat.zero_add,Local.add,backaddr,Nat.zero_add,
    z,Local.add,storebase,Nat.zero_add,Local.add,backbase,Nat.zero_add,
    z,Local.add,storecount,Nat.zero_add,Local.add,backcount,Nat.zero_add,
    z,Local.add,storelabels,Nat.zero_add,backlabels,Nat.zero_add]
  rfl

def unpackTime := 1 + ((p+1) + ((k+1) + ((b+1) + ((w+1) + ((d+1) + (r+1))))))

theorem unpack :
    Local.run prog (unpackTime p k b w d r)
      (wrap (record a p k b w d r) (PrefixRun.result m v)) =
      st .send m a v p k b w d r 0 := by
  rw [unpackTime,Local.add prog 1]
  change Local.run prog _ (st .getlabels m (record a p k b w d r) v 0 0 0 0 0 0 0) = _
  rw [record,Local.add,fetchlabels,Nat.zero_add,Local.add,fetchcount,Nat.zero_add,
    Local.add,fetchbase,Nat.zero_add,Local.add,fetchaddr,Nat.zero_add,Local.add,
    fetchdest,Nat.zero_add,fetchrows,Nat.zero_add]

def ctx (a : Word) (p w r : Nat) : Advance.Context := ⟨a,p,w,r,[]⟩

theorem send :
    Local.run prog (v.length+1) (st .send m a v p k b w d r 0) =
      skip (Advance.boot (ctx (v.reverse ++ a) p w r) m k b d) := by
  induction v generalizing a with
  | nil => rfl
  | cons x v ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (x::a)

theorem reverse :
    Local.run prog a.length (st .reverse m a v p k b w d 0 0) =
      st .reverse m [] (a.reverse ++ v) p k b w d 0 0 := by
  induction a generalizing v with
  | nil => rfl
  | cons x a ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (x::v)

end ATL.Encoding.Listed.Forward.Common.Restricted.Driver
