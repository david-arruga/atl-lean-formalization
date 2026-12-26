import ATL.Complexity.ATSFrameCollect

/-! Exact successful frame receipts refer only to the source sizes,
including multiplicities, and the length of the unparsed suffix.
No assumption about the game or syntax is needed. -/
namespace ATL.Complexity.ATSFrame
open Encoding Listed Wire Pull Local
variable {k p q : Nat}

theorem row_exact (r : Row k p q) (hp : 0 < p) (u : Word) :
    Read (rowJ k p q ((row k p q hp).bits r ++ u)) r u
      (k+1 + Listed.choices r.menus + r.weight) (r.weight * indexWidth q) p
      (k + Listed.choices r.menus) r.weight := by
  let f := fun a => (⟨r.moves a,r.positive a⟩ : Menu q)
  let t := (List.finRange k).flatMap fun a => (menu q).bits (f a)
  have g := pack_exact (menuJ q) (menu q).bits f
    (fun a => (r.moves a).length) (fun a => mass (r.moves a))
    1 (indexWidth q) 0 0 (fun a v => by rw [Nat.zero_add]; exact menu_exact (f a) v) u
  simp only [Nat.zero_add,Nat.mul_one,Nat.mul_zero] at g
  obtain ⟨eq,n,c⟩ := g
  have lab : (label p (r.labels.toList ++ (t ++ u))).trace.out.1 = some (r.labels,t ++ u) := by
    rw [(label_ok ..).erase,(labels_ok p hp _).erase]
    exact readMask_append ..
  have pay : (label p (r.labels.toList ++ (t ++ u))).trace.out.2 = 1 := rfl
  have lc : (label p (r.labels.toList ++ (t ++ u))).work =
      { copies := p, lengths := p, labelSlots := p } := by
    simp [label,fixedJ,prefixWork,cut_spec]
  change Read (rowJ k p q ((r.labels.toList ++ t) ++ u)) _ _ _ _ _ _ _
  rw [List.append_assoc]
  dsimp only [t] at lab pay lc ⊢
  simp only [Read,rowJ,bindJ,lab,pay,lc,eq,n,c,free,pureT,ScanCost.success,add,cells,
    f,Listed.choices,Row.menus,Row.weight,Nat.zero_add,Nat.add_zero,Work.mk.injEq]
  repeat' first | constructor | omega

theorem header_exact (a : Block.Positive) (r : Word) :
    (positive (Field.positive.bits a ++ r)).out = (some (a,r),1) := by
  rw [(positive_ok _).erase]
  exact Prod.ext (Field.roundTrip ..) rfl

theorem start (a : Fin q) (u : Word) :
    (idx q ((Field.dest q).bits a ++ u)).trace.out = (some (a,u),1) ∧
    (idx q ((Field.dest q).bits a ++ u)).work =
      { copies := indexWidth q, indexCells := indexWidth q } := by
  have h := leading a [] u
  simp only [block,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_assoc] at h
  exact ⟨Prod.ext h.1 rfl,h.2⟩

def dirs (x : Source) := x.states.val * (x.players.val+1)

theorem read_exact (x : Source) (u : Word) :
    Read (frameJ (frame.bits (prefixOf x) ++ u)) (prefixOf x) u
      (4 + dirs x + x.menuEntries + x.memberships)
      ((1+x.memberships)*indexWidth x.states.val) (x.states.val*x.atoms.val)
      (dirs x + x.menuEntries) x.memberships := by
  have h := pack_exact (rowJ x.players.val x.atoms.val x.states.val)
    (row _ _ _ x.atoms.property).bits x.rows
    (fun s => Listed.choices (x.rows s).menus) (fun s => (x.rows s).weight)
    (x.players.val+1) (indexWidth x.states.val) x.players.val x.atoms.val
    (fun s v => row_exact _ _ v) u
  obtain ⟨eq,n,c⟩ := h
  simp only [frame,prefixOf,rows,Field.directory,List.append_assoc,Read,frameJ,bindJ,
    header_exact,free,(start _ _).1,(start _ _).2,eq,n,c,pureT,ScanCost.success,cells,add,
    Nat.add_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero,Work.mk.injEq,dirs,Source.menuEntries,
    Source.total,Source.memberships]
  repeat' first | constructor | omega

def summary (x : Source) (u : Word) : Job Frame :=
  ⟨⟨(some (prefixOf x,u),4 + dirs x + x.menuEntries + x.memberships),
      (frame.bits (prefixOf x)).length,dirs x⟩,
    cells ((1+x.memberships)*indexWidth x.states.val) (x.states.val*x.atoms.val)
      (dirs x + x.menuEntries) x.memberships⟩

def preparation (x : Source) :=
  Header.fee x.players.val + (Header.fee x.atoms.val + Header.fee x.states.val)

theorem receipt (x : Source) (u : Word) :
    scan (frame.bits (prefixOf x) ++ u) = (summary x u,preparation x) := by
  apply Prod.ext
  · rw [scan_eq]
    obtain ⟨o,t,c⟩ := read_exact x u
    have b := front_size (prefixOf x) u
    have d := discarded (prefixOf x) u
    rw [← (frame_ok _).erase] at b d
    generalize frameJ (frame.bits (prefixOf x) ++ u) = j at o t c b d ⊢
    obtain ⟨⟨⟨e,n⟩,bits,slots⟩,work⟩ := j
    dsimp only at o t c b d
    rw [o,t,c,b,d]
    rfl
  · simp only [scan,frame,prefixOf,List.append_assoc]
    let r := (Field.dest x.states.val).bits x.start ++
      ((rows x.players x.atoms x.states).bits x.rows ++ u)
    change (Header.prepareFrame (putHeader x.players.val [] ++
      (putHeader x.atoms.val [] ++ (putHeader x.states.val [] ++ r)))).2 = _
    simp only [← putHeader_append,List.nil_append]
    exact Header.signature_cost x.players x.atoms x.states r

theorem cost_exact (x : Source) (u : Word) :
    let w := frame.bits (prefixOf x) ++ u
    (parse w).cost = charge w.length (summary x u) (preparation x) := by
  simp only [parse,receipt]

end ATL.Complexity.ATSFrame
