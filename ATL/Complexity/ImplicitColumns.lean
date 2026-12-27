import ATL.Complexity.ImplicitDirectory

/-! Separate label bits, individual menu sizes and the program from a row prefix. -/
namespace ATL.Complexity.Implicit.Access
open Encoding Guarded ATSPromise ATSRetained.Family Implicit.Stream

variable {X : Type} {C : Context X} {k p q : X → Nat} {w : X → Word}
  {r : (x : X) → Guarded.Row (k x) (p x) (q x)}

def menuTail {k p q : Nat} (r : Guarded.Row k p q) (w : Word) :=
  (Wire.program k q).bits r.program ++ w

def menusAt {k p q : Nat} (r : Guarded.Row k p q) (w : Word) :=
  (Listed.Field.positive.directory k).bits r.menus ++ menuTail r w

theorem columns (b : Num C p) {hp : ∀ x, 0 < p x}
    (d : Emit C (fun x => (Wire.row _ _ _ (hp x)).bits (r x) ++ w x)) :
    Emit C (fun x => (r x).labels.toList) ∧ Emit C (fun x => menusAt (r x) (w x)) := by
  have e (x : X) : (Wire.row _ _ _ (hp x)).bits (r x) ++ w x =
      (r x).labels.toList ++ menusAt (r x) (w x) := by
    change (_ ++ (_ ++ _)) ++ _ = _
    rw [List.append_assoc,List.append_assoc]
    rfl
  simp only [e] at d
  exact ATSCell.separate (by simpa only [Vector.length_toList] using b) d

theorem menuAt {i : (x : X) → Fin (k x)}
    (d : Emit C (fun x => menusAt (r x) (w x))) (a : Num C (fun x => (i x).val)) :
    Num C (fun x => ((r x).menus (i x)).val) := by
  have z := constant C 0
  have t := Stream.total .menus d z z a z z z
  have e (x : X) := indexed _ menuBoundary (r x).menus (i x) (menuTail (r x) (w x))
  unfold pastMenus at e
  unfold menusAt at t
  simp only [e] at t
  simp only [Listed.Field.positive,Block.positive,← putHeader_append,List.nil_append] at t
  exact (Header.read t).1

theorem programAt (d : Emit C (fun x => menusAt (r x) (w x))) (a : Num C k) :
    Emit C (fun x => menuTail (r x) (w x)) := by
  have z := constant C 0
  have t : Emit C (fun x => pastMenus (k x) (menusAt (r x) (w x))) :=
    Stream.total .menus d z z a z z z
  simpa only [menusAt,Validate.menuSuffix] using t

theorem bitAt {i : (x : X) → Fin (p x)} {l : (x : X) → Vector Bool (p x)}
    (d : Emit C (fun x => (l x).toList)) (a : Num C (fun x => (i x).val)) :
    Bit C (fun x => (l x)[(i x).val]) := by
  have h := ATSRetained.Family.lookup d a (fun b => b.getD false)
  simpa [List.getElem?_eq_getElem,(i _).isLt] using h

variable {s : X → Guarded.Input}

theorem Frame.region (v : Frame C s w) {i : (x : X) → Fin (s x).states.val}
    {j : (x : X) → Fin (s x).atoms.val}
    (a : Num C (fun x => (i x).val)) (b : Num C (fun x => (j x).val)) :
    Bit C (fun x => ((s x).rows (i x)).labels[(j x).val]) := by
  have t := columns (r:=fun x => (s x).rows (i x)) v.atoms (v.atRow (i:=i) a)
  exact bitAt (i:=j) (l:=fun x => ((s x).rows (i x)).labels) t.1 b

end ATL.Complexity.Implicit.Access
