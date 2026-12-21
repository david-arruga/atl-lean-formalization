import ATL.Encoding.ArrivalTaggedMenu

/-! Thread a single counter through every row of the dictionary. -/
namespace ATL.Encoding.Listed.Forward.Tags
open Wire.Pull.Header Slices
variable {k p u : Nat}

structure BlockResult where
  out : Segment
  next : Counter
  digits : Nat

def render (u : Nat) (c : Counter) (r : Part k p) : BlockResult :=
  let cache := ActionBits.store r.menus
  let m := mark u c cache
  let groups := (List.finRange k).map (proposals r.menus m.1)
  let stream := r.labels.toList ++ groups.flatMap menu
  let reads := (groups.map fun g => (g.map Prod.snd).sum).sum
  ⟨⟨stream,ActionBits.size cache,reads⟩,m.2,((m.1.map Prod.snd).map List.length).sum⟩

theorem count (d : Menus k) : (ActionBits.store d).length = entries d := by
  rw [ActionBits.store,List.length_map,Wire.Pull.Path.count]

theorem render_eq (hp : 0 < p) (fallback : Fin u) (b : Nat) (r : Part k p)
    (bound : b + entries r.menus ≤ u) :
    render u (build b) r =
      ⟨ActionBits.render hp fallback b r,build (b+entries r.menus),
        entries r.menus*indexWidth u⟩ := by
  have fit : b+(ActionBits.store r.menus).length ≤ u := by rw [count]; exact bound
  simp only [render,final_counter,tag_bits _ _ fit,count]
  simp only [List.flatMap_map,
    proposals_eq _ fallback _ _ fit,menu_eq,List.map_map,Function.comp_def,encodeResult,
    ActionBits.render,Field.pack_map]
  rfl

def volume (rs : List (Part k p)) := (rs.map fun r => entries r.menus).sum

def rows (u : Nat) : Counter → List (Part k p) → BlockResult
  | c, [] => ⟨⟨[],0,0⟩,c,0⟩
  | c, r::rs =>
    let t := render u c r
    let l := rows u t.next rs
    ⟨join t.out l.out,l.next,t.digits+l.digits⟩

theorem rows_eq (hp : 0 < p) (fallback : Fin u) (b : Nat) (rs : List (Part k p))
    (bound : b+volume rs ≤ u) :
    rows u (build b) rs =
      ⟨ActionBits.rows hp fallback b rs,build (b+volume rs),volume rs*indexWidth u⟩ := by
  induction rs generalizing b with
  | nil => simp [rows,ActionBits.rows,volume]
  | cons r rs ih =>
    have v : volume (r::rs) = entries r.menus + volume rs := rfl
    rw [v] at bound
    rw [rows,render_eq hp fallback b r (by omega),ActionBits.rows,v]
    have h := ih (b+entries r.menus) (by omega)
    simp only [h,Nat.add_assoc,Nat.add_mul]

end ATL.Encoding.Listed.Forward.Tags
