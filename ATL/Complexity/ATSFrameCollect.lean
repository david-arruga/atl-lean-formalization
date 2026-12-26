import ATL.Complexity.ATSFrame

/-! Exact event counts on the canonical prefix. A completed block
charges one length inspection per element except at the innermost
destination list, whose elements only incur staging and construction. -/
namespace ATL.Complexity.ATSFrame
open Encoding Listed Wire Pull Local
variable {α β : Type}

/-- Local counters, grouped by index bits, label bits, elements
subject to a length scan, and listed destinations. -/
def cells (i l d m : Nat) : Work where
  copies := i+l
  indexCells := i
  labelSlots := l
  lengths := l+d
  staged := d+m
  conses := d+m

def Read (j : Job α) (a : α) (r : Word) (n i l d m : Nat) : Prop :=
  j.trace.out.1 = some (a,r) ∧ j.trace.out.2 = n ∧ j.work = cells i l d m

theorem collect_exact (reader : Word → Job α) (bits : α → Word)
    (f : β → α) (e m : β → Nat) (a b d l : Nat)
    (one : ∀ s r, Read (reader (bits (f s) ++ r)) (f s) r
      (a + e s + m s) (m s * b) l (d + e s) (m s))
    (xs : List β) (u : Word) :
    Read (collect true reader xs.length ((xs.flatMap fun s => bits (f s)) ++ u))
      (xs.map f) u
      (xs.length*a + (xs.map e).sum + (xs.map m).sum)
      ((xs.map m).sum * b) (xs.length*l)
      (xs.length*(d+1) + (xs.map e).sum) (xs.map m).sum := by
  induction xs with
  | nil => simp [Read,collect,free,pureT,ScanCost.success,cells]
  | cons s xs ih =>
    obtain ⟨hh,ht,hw⟩ := one s ((xs.flatMap fun t => bits (f t)) ++ u)
    obtain ⟨th,tt,tw⟩ := ih
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,collect]
    simp only [Read,Local.charge,bindJ,hh,ht,hw,th,tt,tw,Option.isSome_some,if_true,
      free,pureT,ScanCost.success,add,cells,List.map_cons,List.sum_cons,Work.mk.injEq,
      Nat.succ_mul,Nat.add_mul]
    repeat' first | constructor | omega

theorem pack_exact {k : Nat} (reader : Word → Job α) (bits : α → Word)
    (f : Fin k → α) (e m : Fin k → Nat) (a b d l : Nat)
    (one : ∀ s r, Read (reader (bits (f s) ++ r)) (f s) r
      (a + e s + m s) (m s * b) l (d + e s) (m s)) (u : Word) :
    let E := ((List.finRange k).map e).sum
    let M := ((List.finRange k).map m).sum
    Read (packJ reader k (((List.finRange k).flatMap fun s => bits (f s)) ++ u))
      f u (k*a + E + M) (M*b) (k*l) (k*(d+1)+E) M := by
  have h := collect_exact reader bits f e m a b d l one (List.finRange k) u
  rw [List.length_finRange] at h
  obtain ⟨hh,ht,hw⟩ := h
  simp only [Read,packJ,bindJ,hh,ht,hw,List.length_map,List.length_finRange,
    dite_true,Directory.indexed_eq,Field.pack_map,free,pureT,ScanCost.success,
    add,cells,Nat.add_zero,and_self]

variable {q k p : Nat}

theorem destinations (xs : List (Fin q)) (u : Word) :
    (collect false (idx q) xs.length (block xs u)).trace.out.2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨eq,_⟩ := leading a xs u
    obtain ⟨yes,_⟩ := successful xs u
    rw [List.length_cons,collect]
    simp only [Local.charge,bindJ,eq,yes,ih,Option.isSome_some,if_true,free,pureT,
      ScanCost.success,Nat.add_zero]
    exact Nat.add_comm 1 _

theorem proposal_exact (xs : List (Fin q)) (u : Word) :
    Read (proposals q (((Field.dest q).list.bits xs) ++ u)) xs u
      (1+xs.length) (xs.length * indexWidth q) 0 0 xs.length := by
  obtain ⟨h,c⟩ := successful xs u
  have t := destinations xs u
  change Read (proposals q ((Field.count.bits xs.length ++ _) ++ u)) _ _ _ _ _ _ _
  rw [List.append_assoc]
  have ok : (unary (Field.count.bits xs.length ++ block xs u)).out.1 =
      some (xs.length,block xs u) := by
    rw [(unary_ok _).erase]
    exact Field.roundTrip ..
  change Read (proposals q (Field.count.bits xs.length ++ block xs u)) _ _ _ _ _ _ _
  have pay : (unary (Field.count.bits xs.length ++ block xs u)).out.2 = 1 := by
    rw [(unary_ok _).erase]
    rfl
  simp only [Read,proposals,bindJ,free,ok,h,c,t,pay,add,cells,Nat.zero_add,
    Nat.add_zero,and_self]

theorem menu_exact (v : Menu q) (u : Word) :
    Read (menuJ q ((menu q).bits v ++ u)) v u
      (1 + v.val.length + mass v.val) (mass v.val * indexWidth q) 0
      v.val.length (mass v.val) := by
  have h := collect_exact (proposals q) (Field.dest q).list.bits id
      (fun _ => 0) List.length 1 (indexWidth q) 0 0
      (fun s r => proposal_exact s r) v.val u
  have zero : ∀ xs : List (List (Fin q)), (xs.map (fun _ => 0)).sum = 0 := by
    intro xs
    induction xs <;> simp [*]
  simp only [id,zero,List.map_id_fun,Nat.add_zero,Nat.mul_one,Nat.mul_zero] at h
  obtain ⟨h,t,c⟩ := h
  let r := v.val.flatMap (Field.dest q).list.bits ++ u
  have ok : (unary (Field.count.bits v.val.length ++ r)).out.1 =
      some (v.val.length,r) := by
    rw [(unary_ok _).erase]
    exact Field.roundTrip ..
  have pay : (unary (Field.count.bits v.val.length ++ r)).out.2 = 1 := by
    rw [(unary_ok _).erase]
    rfl
  change Read (menuJ q ((Field.count.bits v.val.length ++ _) ++ u)) _ _ _ _ _ _ _
  rw [List.append_assoc]
  dsimp only [r] at ok pay
  simp only [Read,menuJ,bindJ,free,ok,pay,h,t,c,dif_pos v.property,pureT,
    ScanCost.success,add,cells,mass,Nat.zero_add,Nat.add_zero,Nat.add_assoc,
    Nat.mul_one,and_self]

end ATL.Complexity.ATSFrame
