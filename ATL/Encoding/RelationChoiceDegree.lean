import ATL.Encoding.RelationChoiceRows
import ATL.Complexity.NumberingWeight
import ATL.Encoding.SerialSize

/-! Exact edge counts. A state of arity d contributes 3d edges
plus one for an existential state. Its d tags each contribute d+2. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity ClaimGame Vertex

open Numbering

variable {n a H : Nat} (M : Machine n a) (B : ClaimGame.Board n a H)

def stateEdges (n a H : Nat) :=
  3 * rootCount n a H + 1 + (4 + 4) +
    (claims n a H * (3 * tripleCount n a + 1) + challenges n a H * 9)

def tagEdges (n a H : Nat) :=
  rootCount n a H * (2 + rootCount n a H) +
    ((3 + 3) + (claims n a H * tripleCount n a * (2 + tripleCount n a) +
      challenges n a H * 3 * 5))

def edgeCount (n a H : Nat) := stateEdges n a H + tagEdges n a H

def degree (v : Vertex (Choice (n := n) (a := a) (H := H))) :=
  (neighbours (arena M B) ClaimGame.choices v).length

theorem state_degree (s : Node n a H) :
    three.weight (fun i => degree M B (vertexUnpack (.inl (s,i)))) =
      3 * menu s + (if owner s = 1 then 0 else 1) := by
  change degree M B (.base s false) + (degree M B (.base s true) +
    (degree M B (.ask s none) + 0)) = _
  by_cases h : owner s = 1 <;> simp [degree,neighbours,arena,h,offers] <;> omega

theorem tag_degree (t : Tag n a H) :
    three.weight (fun i => degree M B (vertexUnpack (.inr (t,i)))) = 2 + menu t.1 := by
  obtain ⟨s,j⟩ := t
  change degree M B (.pin s j false) + (degree M B (.pin s j true) +
    (degree M B (.ask s (some j)) + 0)) = _
  simp [degree,neighbours,offers]
  omega

private theorem wTransport {α β : Type} {q : Nat} (c : Numbering α q)
    (p : β → α) (u : α → β) (l r) (f : β → Nat) :
    (c.transport p u l r).weight f = c.weight (fun x => f (u x)) := rfl

theorem state_edges :
    (states n a H).weight (fun s => three.weight fun i =>
      degree M B (vertexUnpack (.inl (s,i)))) = stateEdges n a H := by
  simp only [state_degree,states,wTransport,weight_sum]
  rw [weight_const (n := claims n a H) _ _ (3 * tripleCount n a + 1) (by rintro ⟨_,_,_⟩; rfl),
    weight_const (n := challenges n a H) _ _ 9 (by rintro ⟨_,_,_⟩; rfl)]
  rfl

private theorem wCast {α : Type} {m k : Nat} {e : Numbering α m = Numbering α k}
    (c : Numbering α k) (f : α → Nat) (h : m = k) :
    (e.mpr c).weight f = c.weight f := by subst k; rfl

theorem tag_edges :
    (tags n a H).weight (fun t => three.weight fun i =>
      degree M B (vertexUnpack (.inr (t,i)))) = tagEdges n a H := by
  simp only [tag_degree,tags]
  erw [wCast _ _ (by rfl),wCast _ _ (by exact Nat.add_assoc _ _ _),wTransport,weight_sum,weight_sum,
    weight_sum,weight_sum]
  rw [weight_const _ _ (2 + rootCount n a H) (by intro; rfl),
    weight_const _ _ 3 (by intro; rfl),weight_const _ _ 3 (by intro; rfl),
    weight_const _ _ (2 + tripleCount n a) (by rintro ⟨⟨_,_,_⟩,_⟩; rfl),
    weight_const _ _ 5 (by rintro ⟨⟨_,_,_⟩,_⟩; rfl)]
  rfl

theorem count_eq (b : Bool) : Serial.count (sideGraph M B b) = edgeCount n a H := by
  change ((List.finRange _).map fun i =>
    ((neighbours (arena M B) ClaimGame.choices ((numberedVertices n a H).decode i)).map
      (numberedVertices n a H).encode).length).sum = _
  simp only [List.length_map,List.finRange,List.map_ofFn,Function.comp_def]
  change (numberedVertices n a H).weight (degree M B) = _
  unfold numberedVertices vertices
  rw [wTransport,weight_sum,weight_prod,weight_prod,state_edges,tag_edges]
  rfl

end ATL.Encoding.Listed.Relation.ChoiceGraph
