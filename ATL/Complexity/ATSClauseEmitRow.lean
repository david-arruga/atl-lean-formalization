import ATL.Complexity.ATSClauseEmitMenus

/-! MC-011. The clause challenger has n choices. Each of the m
variables has two. Separating this first menu in the time estimate
avoids charging for n choices at each variable. -/
namespace ATL.Complexity.ATSClauses.Emit
open Encoding
variable {m n : Nat} (x : Instance m n) (p : Point n)

/-- At most three literal signs are tested for the unique label.
The additional per-row block covers dispatch and point generation. -/
def writeRow : Tape :=
  extra 24 (join ⟨[label x p.2],32,by change 1 ≤ 32; decide⟩ (sweep (entry x p) (players m)))

theorem players_order (m : Nat) :
    players m = (List.finRange (players m).length).map (@name m) := by
  apply List.ext_getElem
  · simp
  · intro i h hi
    rw [List.getElem_map,List.getElem_finRange]
    rfl

theorem writeRow_out (s : S n) :
    (writeRow x (s,decode s)).out =
      (Listed.Wire.row (players m).length 1 (states n).length (by decide)).bits (row x s) := by
  have item (a : Player m) :
      (entry x (s,decode s) a).out =
        (Listed.Field.dest (states n).length).list.list.bits
          ((menu x (decode s) a).map fun ts => ts.map encode) := by
    simpa only [encode_decode] using entry_out x a (decode s)
  change [label x (decode s)] ++ (sweep (entry x (s,decode s)) (players m)).out =
    [label x (decode s)] ++ (List.finRange (players m).length).flatMap (fun a =>
      (Listed.Field.dest (states n).length).list.list.bits ((row x s).moves a))
  rw [sweep_out]
  have h (f : Player m → Word) :
      (players m).flatMap f =
        (List.finRange (players m).length).flatMap (fun i => f (name i)) := by
    have := congrArg (fun l => l.flatMap f) (players_order m)
    simpa only [List.flatMap_map,Function.comp_def] using this
  rw [h]
  simp only [item,menu,row,List.map_map,Function.comp_def]

theorem writeRow_menus :
    (writeRow x p).cost ≤ (m+n+1) * (8*cap p+124) := by
  let k := 2*cap p+15
  have c : (entry x p none).cost ≤ n*k+11 := by
    have := entry_bound x p none
    change (entry x p none).cost ≤ (List.finRange n).length*k+11 at this
    rw [List.length_finRange] at this
    exact this
  have d (i : Fin m) : (entry x p (some i)).cost ≤ 2*k+11 := entry_bound x p (some i)
  have f := sweep_bound (entry x p) ((List.finRange m).map some) (K := 2*k+11)
    (fun a ha => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact d i)
  rw [List.length_map,List.length_finRange] at f
  have b := join_bound _ _ c f
  have g : (sweep (entry x p) (players m)).cost ≤
      6 + (2*(n*k+11)+(m*(2*(2*k+11)+8)+1)+2) := Nat.add_le_add_left b _
  have j := join_bound (⟨[label x p.2],32,by change 1 ≤ 32; decide⟩ : Tape) _ (Nat.le_refl _) g
  simp only [writeRow,extra]
  apply Nat.le_trans (Nat.add_le_add_left j 24)
  change 24 + (2*32 + _ + 2) ≤ _
  have eq : 8*cap p+124 = 4*k+64 := by unfold k; omega
  have e : 2*(2*k+11)+8 = 4*k+30 := by omega
  rw [eq,e,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_add m,Nat.mul_add m,
    Nat.mul_add n _ 64,← Nat.mul_assoc m 4,← Nat.mul_assoc n 4,
    Nat.mul_comm m 4,Nat.mul_comm n 4,Nat.mul_assoc 4,Nat.mul_assoc 4]
  omega

def rate (n : Nat) := 96*indexWidth (8*n+1)+1024

theorem writeRow_bound :
    (writeRow x p).cost ≤ (m+n+1) * (visits p * rate n) := by
  apply Nat.le_trans (writeRow_menus x p)
  apply Nat.mul_le_mul_left
  have h := visits_pos p
  have e : rate n = 8*(12*indexWidth (8*n+1)+87)+328 := by unfold rate; omega
  rw [e,cap,Nat.mul_add (visits p) _ 328,← Nat.mul_assoc (visits p) 8,
    Nat.mul_comm (visits p) 8,Nat.mul_assoc 8]
  omega

end ATL.Complexity.ATSClauses.Emit
