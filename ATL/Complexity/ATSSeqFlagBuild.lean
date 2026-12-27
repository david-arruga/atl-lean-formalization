import ATL.Complexity.ATSSeqFlagControl

/-! Supply the exact level arrays from the shared tableau and the
presence and answer masks, including unavailable history positions. -/
namespace ATL.Complexity.ATSRetained.Family.Level
open Encoding ATSSNSAT Access
variable {X : Type} {C : Context X} {m n p : X → Nat}
  {slot : (x : X) → Bool → Fin (p x) → Fin (m x)}

theorem controlRow (hm : Num C m) (hp : Num C p)
    (hs : ∀ x b i, (slot x b i).val = (if b then p x+i.val else i.val))
    {r : (x : X) → Fin (p x)} (u : Num C (fun x => (r x).val)) :
    ArrayOf C id (fun x => (List.finRange (3*p x)).map (controls (slot x) (r x))) := by
  let z := product (constant C 3) hp
  apply tabulate z (code:=id) (f:=fun x => controls (slot x) (r x))
  let D := extend z
  have div := quotient (index z) (constant D 3) (fun _ => by decide)
  have rem := remainder (index z) (constant D 3) (fun _ => by decide)
  unfold controls packet sequence
  simp only [List.flatMap_map,id_eq]
  apply static (List.finRange 3) (f:=fun (t : Item (fun x => 3*p x)) i =>
    ATSFlagScan.flags (item (Link.control (slot t.1) (r t.1)
      ⟨t.2.val/3,by have : t.2.val < 3*p t.1 := t.2.isLt; omega⟩ ⟨t.2.val%3,by omega⟩ i)))
  intro i
  exact frame (controlItem (C:=D) (M:=fun t => m t.1) (P:=fun t => p t.1)
    (slot:=fun t => slot t.1) (lift z hm) (lift z hp) (fun t => hs t.1)
    (r:=fun t => r t.1) (t:=fun t => ⟨t.2.val/3,by have : t.2.val < 3*p t.1 := t.2.isLt; omega⟩)
    (k:=fun t => ⟨t.2.val%3,by omega⟩) (lift z u) div rem i)

theorem joined {g : (x : X) → ATSClauses.Instance (m x) (n x)} (a : Available C g)
    (hp : Num C p) (hs : ∀ x b i, (slot x b i).val = (if b then p x+i.val else i.val)) :
    Ready C (m:=m) (n:=fun x => n x+3*p x) (p:=p) (fun x => Link.join (g x) (slot x)) := by
  refine ⟨a.vars,plus a.count (product (constant C 3) hp),hp,?_⟩
  apply tabulate hp (code:=sequence id) (f:=fun x => rows (Link.join (g x) (slot x)))
  simp only [row_eq]
  exact join (a.up hp).rows (controlRow (C:=extend hp) (m:=fun t => m t.1)
    (p:=fun t => p t.1) (slot:=fun t => slot t.1) (lift hp a.vars) (lift hp hp)
    (fun t => hs t.1) (r:=fun t => t.2) (index hp))

open ATSClauses ATSVerifier
variable {H k : X → Nat} {w : X → Word} {q a : Nat} (M : Machine q a)

theorem shared (h : Num C H) (z : Num C p) (v : Num C k) (e : Emit C w) :
    let f := fun x => formula M (H x) (p x+p x+k x) (w x)
    Ready C (m:=fun x => CNF.variables (f x)) (n:=fun x => CNF.count (f x)+3*p x)
      (p:=p) (fun x => ATSSequential.game M (H x) (p x) (k x) (w x)) := by
  intro f
  let b := plus (plus z z) v
  have c := countNum q a h b
  have u := formulaOf M h b e
  have t := volume u
  have ok : Available C (m:=fun x => CNF.variables (f x)) (n:=fun x => CNF.count (f x))
      (fun x => CNF.translate (f x)) :=
    ⟨plusOne (plus c t),plusOne (plus t u.length),translate c u⟩
  simp only [ATSSequential.game,Link.game,CNF.writer_out]
  exact joined ok z (slot:=fun x b i => CNF.input (CNF.volume (f x))
    (History.slot q a (H x) (p x) (k x) b i)) (fun _ _ _ => rfl)

end ATL.Complexity.ATSRetained.Family.Level
