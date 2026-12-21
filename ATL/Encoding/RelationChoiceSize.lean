import ATL.Encoding.RelationChoiceDegree

/-! Quadratic vertex, label and edge budgets for a fixed source
signature. The explicit labels alone can cost a quartic number of bits. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity ClaimGame Vertex

open Circular

def lengthAt (n a H w : Nat) :=
  let q := vertexCount n a H
  let p := entryCount n a H + 1
  let e := edgeCount n a H
  p + 4 + 2 * (q+1 + w + q*(p+1) + e*(3+w))

variable {n a H : Nat} (M : Machine n a) (B : ClaimGame.Board n a H)

theorem output_length :
    (output M B).length = lengthAt n a H (indexWidth (vertexCount n a H)) := by
  rw [output,Serial.pair_size,Serial.input,List.length_append,List.length_append,
    Serial.adjacency_size,Serial.adjacency_size,count_eq,count_eq]
  change (putHeader (entryCount n a H + 1) []).length + _ + _ + _ = _
  rw [putHeader_length,List.length_nil]
  unfold lengthAt vertexCount
  dsimp only
  rw [Nat.mul_add (edgeCount n a H) 3, Nat.mul_add (edgeCount n a H) 1,Nat.mul_one]
  omega

/-- A coefficient may depend on the machine, but is fixed before H. -/
def Growth (d : Nat) (f : Nat → Nat) := ∃ c : Nat, ∀ h, f h ≤ c * (h+1)^d

namespace Growth
variable {d e : Nat} {f g : Nat → Nat}

theorem const (d c : Nat) : Growth d (fun _ => c) :=
  ⟨c,fun h => Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))⟩

theorem add (u : Growth d f) (v : Growth d g) : Growth d (fun h => f h + g h) := by
  obtain ⟨a,u⟩ := u
  obtain ⟨b,v⟩ := v
  exact ⟨a+b,fun h => by rw [Nat.add_mul]; exact Nat.add_le_add (u h) (v h)⟩

theorem mul (u : Growth d f) (v : Growth e g) : Growth (d+e) (fun h => f h * g h) := by
  obtain ⟨a,u⟩ := u
  obtain ⟨b,v⟩ := v
  refine ⟨a*b,fun h => Nat.le_trans (Nat.mul_le_mul (u h) (v h)) ?_⟩
  rw [Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem raise (u : Growth d f) (h : d ≤ e) : Growth e f := by
  obtain ⟨a,u⟩ := u
  exact ⟨a,fun i => Nat.le_trans (u i) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h))⟩

theorem clock (u : Growth d f) (k : Nat) :
    ∃ c : Nat, ∀ w : Word, f (height k w) ≤ c * (w.length+2)^((k+1)*d) := by
  obtain ⟨a,u⟩ := u
  refine ⟨a*2^d,fun w => Nat.le_trans (u _) ?_⟩
  rw [Nat.mul_assoc,Nat.pow_mul,← Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have t := (bits_spec w.length ((w.length+2)^k)).2
  have x : (w.length+2)^k ≤ (w.length+2)^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have y : w.length+2 ≤ (w.length+2)^(k+1) := by
    simpa using Nat.pow_le_pow_right (n := w.length+2) (by omega) (show 1 ≤ k+1 by omega)
  unfold width at t
  unfold height
  omega
end Growth

open Growth

theorem quadratic (n a : Nat) :
    Growth 2 (entryCount n a) ∧ Growth 2 (vertexCount n a) ∧ Growth 2 (edgeCount n a) := by
  have t : Growth 1 (fun h => h) := ⟨1,by simp⟩
  have u := t.add (const 1 1)
  have w : Growth 1 width := (const 0 4).mul u
  have r : Growth 1 (rootCount n a) := w.mul (const 0 _)
  have c : Growth 2 (claims n a) := u.mul (w.mul (const 0 _))
  have j : Growth 2 (challenges n a) := t.mul (w.mul (const 0 _))
  have s : Growth 2 (stateCount n a) := (const 2 _).add (c.add j)
  have x : Growth 2 (entryCount n a) := ((r.raise (by decide : 1 ≤ 2)).add (const 2 2)).add
    ((c.mul (const 0 _)).add (j.mul (const 0 3)))
  have l : Growth 2 (stateEdges n a) :=
    ((((const 1 3).mul r).add (const 2 1)).add (const 2 _)).add
      ((c.mul (const 0 _)).add (j.mul (const 0 9)))
  have b : Growth 2 (tagEdges n a) :=
    (r.mul ((const 1 2).add r)).add ((const 2 _).add
      (((c.mul (const 0 _)).mul (const 0 _)).add ((j.mul (const 0 3)).mul (const 0 5))))
  exact ⟨x,(s.mul (const 0 3)).add (x.mul (const 0 3)),l.add b⟩

def budget (n a H : Nat) := lengthAt n a H (vertexCount n a H)

theorem output_le : (output M B).length ≤ budget n a H := by
  have h : indexWidth (vertexCount n a H) ≤ vertexCount n a H :=
    (indexWidth_le_iff ..).mpr ⟨Nat.zero_lt_of_lt (sideGraph M B false).start.isLt,
      Nat.le_of_lt Nat.lt_two_pow_self⟩
  rw [output_length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left h _) _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)))) _

theorem quartic (n a : Nat) : Growth 4 (budget n a) := by
  obtain ⟨x,q,e⟩ := quadratic n a
  have p := x.add (const 2 1)
  have up : 2 ≤ 4 := by decide
  exact ((p.add (const 2 4)).raise up).add ((const 0 2).mul
    (((((q.add (const 2 1)).add q).raise up).add (q.mul (p.add (const 2 1)))).add
      (e.mul ((const 2 3).add q))))

theorem polynomial_output (n a k : Nat) :
    ∃ c : Nat, ∀ (D : Machine n a) (w : Word),
      (reductionWord D k w).length ≤ c * (w.length+2)^((k+1)*4) := by
  obtain ⟨c,h⟩ := (quartic n a).clock k
  exact ⟨c,fun D w => Nat.le_trans (output_le D _) (h w)⟩

end ATL.Encoding.Listed.Relation.ChoiceGraph
