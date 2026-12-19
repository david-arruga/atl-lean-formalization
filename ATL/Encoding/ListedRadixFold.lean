import ATL.Encoding.ListedRadixCursor

namespace ATL.Encoding.Listed.Wire.Pull.Radix
open Schedule Block

variable {k p q : Nat}

def product : List Positive → Path.Built
  | [] => empty.product
  | n :: ns =>
    let t := product ns
    let d := Path.expand t.items (List.finRange n.val)
    ⟨d.1,t.cells+d.2,t.actions+d.2,t.levels+1⟩

theorem product_eq (d : Menus k) :
    product ((List.finRange k).map d) = Path.build d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,product,Path.build]
    have h : product ((List.finRange k).map (d ∘ Fin.succ)) = Path.build (tailMenus d) := ih _
    rw [h]

theorem fold_product (es : List Entry) :
    (es.foldr extend empty).product = product (es.map Entry.radix) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp only [List.foldr_cons,List.map_cons,extend,down_expand,ih,product]

theorem fold_header (es : List Entry) :
    (es.foldr extend empty).prefixBits = es.flatMap fun a => Block.positive.bits a.radix := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp only [List.foldr_cons,extend,header_append,ih,List.flatMap_cons]
    rfl

theorem fold_counts (es : List Entry) :
    let b := es.foldr extend empty
    b.visits = (es.map Entry.visits).sum ∧
    b.log = es.flatMap Entry.log ∧
    b.alternatives = (es.map fun a => a.radix.val).sum ∧
    b.headerBits = b.alternatives + es.length ∧ b.product.levels = es.length := by
  induction es with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons a es ih =>
    obtain ⟨v,l,x,y,z⟩ := ih
    simp only [List.foldr_cons,extend,header_eq,down_expand,List.map_cons,List.sum_cons,
      List.flatMap_cons,List.length_cons,v,l,y,x,z]
    simp only [true_and,and_true]
    omega

def sizes (read : Read k p q) : Menus k := fun i => (inspect read i).radix

theorem ready (read : Read k p q) :
    let b := prepare read
    let d := sizes read
    b.product = Path.build d ∧
    b.prefixBits = (headers d (List.finRange k)).1 ∧
    b.visits = ((List.finRange k).map fun i => (inspect read i).visits).sum ∧
    b.log = (List.finRange k).flatMap (fun i => (inspect read i).log) ∧
    b.alternatives = Listed.choices d ∧
    b.headerBits = Listed.choices d + k ∧ b.product.levels = k := by
  have f := fold_counts ((List.finRange k).map (inspect read))
  rw [prepare_eq]
  dsimp only
  constructor
  · rw [fold_product,List.map_map]
    exact product_eq _
  constructor
  · rw [fold_header,List.flatMap_map,headers_eq,Block.seq_bits]
    rfl
  simpa only [List.map_map,List.flatMap_map,Function.comp_def,List.length_map,
    List.length_finRange,sizes,Listed.choices,f.2.2.1] using f

end ATL.Encoding.Listed.Wire.Pull.Radix
