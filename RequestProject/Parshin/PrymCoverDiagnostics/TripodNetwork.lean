module
public import RequestProject.Parshin.Envelope.GraphEnergy
public import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCoverDiagnostics

/-!
The explicit incidence graph of the maximal mod-two cover of a compact-type
tripod with three elliptic tails. This file constructs and counts the finite
network. It does not construct a degenerating algebraic curve or identify an
analytic Quillen metric with a graph invariant.
-/

abbrev TripodDeck := Fin 4 × (Fin 4 × Fin 4)
abbrev TripodTail := Fin 3 × (Fin 4 × Fin 4)
abbrev TripodVertex := TripodDeck ⊕ TripodTail
abbrev TripodEdge := Fin 3 × TripodDeck

def tailProjection (i : Fin 3) (g : TripodDeck) : Fin 4 × Fin 4 :=
  if i = 0 then g.2 else if i = 1 then (g.1,g.2.2) else (g.1,g.2.1)

def tailLift (i : Fin 3) (t : Fin 4 × Fin 4) (h : Fin 4) : TripodDeck :=
  if i = 0 then (h,t) else if i = 1 then (t.1,(h,t.2)) else (t.1,(t.2,h))

theorem tailProjection_lift (i : Fin 3) (t : Fin 4 × Fin 4) (h : Fin 4) :
    tailProjection i (tailLift i t h) = t := by
  fin_cases i <;> rfl

def tripodSource (e : TripodEdge) : TripodVertex := Sum.inl e.2

def tripodTarget (e : TripodEdge) : TripodVertex :=
  Sum.inr (e.1,tailProjection e.1 e.2)

def tripodIncident (v : TripodVertex) : Finset TripodEdge :=
  Finset.univ.filter (fun e => tripodSource e = v ∨ tripodTarget e = v)

def tripodValence (v : TripodVertex) : ℕ := (tripodIncident v).card

def tripodVertexGenus : TripodVertex → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

def tripodCanonicalWeight : TripodVertex → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 4

/-- Genuine finite incidence counts, including the tail valence four. -/
theorem tripod_valence : ∀ v : TripodVertex,
    tripodValence v = match v with | Sum.inl _ => 3 | Sum.inr _ => 4 := by
  decide +kernel

theorem tripod_canonical_weight (v : TripodVertex) :
    tripodCanonicalWeight v + 2 = tripodValence v + 2*tripodVertexGenus v := by
  rw [tripod_valence v]
  cases v <;> rfl

theorem tripod_counts :
    Fintype.card TripodDeck = 64 ∧ Fintype.card TripodTail = 48 ∧
    Fintype.card TripodVertex = 112 ∧ Fintype.card TripodEdge = 192 := by
  norm_num [TripodDeck,TripodTail,TripodVertex,TripodEdge,Fintype.card_prod,Fintype.card_sum]

theorem tripod_vertex_genus_sum : (∑ v : TripodVertex,tripodVertexGenus v) = 48 := by
  decide +kernel

def tripodCycleCount : ℕ := Fintype.card TripodEdge - Fintype.card TripodVertex + 1

def tripodWeightedGenus : ℕ := tripodCycleCount + ∑ v : TripodVertex,tripodVertexGenus v

theorem tripod_cycle_count : tripodCycleCount = 81 := by
  unfold tripodCycleCount
  rw [tripod_counts.2.2.1,tripod_counts.2.2.2]

theorem tripod_weighted_genus : tripodWeightedGenus = 129 := by
  rw [tripodWeightedGenus,tripod_cycle_count,tripod_vertex_genus_sum]

/-- Undirected adjacency from the actual edges. -/
def tripodAdjacent (v w : TripodVertex) : Prop :=
  ∃ e : TripodEdge,
    (tripodSource e = v ∧ tripodTarget e = w) ∨
    (tripodSource e = w ∧ tripodTarget e = v)

theorem tripod_center_steps (g h : TripodDeck) (i : Fin 3)
    (hdrop : tailProjection i g = tailProjection i h) :
    Relation.ReflTransGen tripodAdjacent (Sum.inl g) (Sum.inl h) := by
  apply Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (show tripodAdjacent (Sum.inl g)
      (Sum.inr (i,tailProjection i g)) from ⟨(i,g),Or.inl ⟨rfl,rfl⟩⟩))
  apply Relation.ReflTransGen.single
  exact ⟨(i,h),Or.inr ⟨rfl,by simp [tripodTarget,hdrop]⟩⟩

theorem tripod_centers_connected (g h : TripodDeck) :
    Relation.ReflTransGen tripodAdjacent (Sum.inl g) (Sum.inl h) := by
  let g₁ : TripodDeck := (h.1,g.2)
  let g₂ : TripodDeck := (h.1,(h.2.1,g.2.2))
  exact (tripod_center_steps g g₁ 0 rfl).trans
    ((tripod_center_steps g₁ g₂ 1 rfl).trans
      (tripod_center_steps g₂ h 2 rfl))

/-- Connectivity is proved by explicit coordinate-changing paths. -/
theorem tripod_connected (v w : TripodVertex) :
    Relation.ReflTransGen tripodAdjacent v w := by
  have henter (i : Fin 3) (t : Fin 4 × Fin 4) :
      Relation.ReflTransGen tripodAdjacent (Sum.inr (i,t))
        (Sum.inl (tailLift i t 0)) := by
    apply Relation.ReflTransGen.single
    exact ⟨(i,tailLift i t 0),Or.inr ⟨rfl,by simp [tripodTarget,tailProjection_lift]⟩⟩
  have hexit (i : Fin 3) (t : Fin 4 × Fin 4) :
      Relation.ReflTransGen tripodAdjacent (Sum.inl (tailLift i t 0))
        (Sum.inr (i,t)) := by
    apply Relation.ReflTransGen.single
    exact ⟨(i,tailLift i t 0),Or.inl ⟨rfl,by simp [tripodTarget,tailProjection_lift]⟩⟩
  cases v with
  | inl g =>
      cases w with
      | inl h => exact tripod_centers_connected g h
      | inr t => exact (tripod_centers_connected g (tailLift t.1 t.2 0)).trans (hexit t.1 t.2)
  | inr t =>
      cases w with
      | inl h => exact (henter t.1 t.2).trans (tripod_centers_connected (tailLift t.1 t.2 0) h)
      | inr u =>
          exact (henter t.1 t.2).trans
            ((tripod_centers_connected (tailLift t.1 t.2 0) (tailLift u.1 u.2 0)).trans
              (hexit u.1 u.2))

def tripodLengths (ell : Fin 3 → ℝ) (e : TripodEdge) : ℝ := ell e.1

/-- Actual conductance Laplacian of the finite incidence network. -/
def tripodLaplacian (ell : Fin 3 → ℝ) (u : TripodVertex → ℝ) : TripodVertex → ℝ :=
  Envelope.laplacian tripodSource tripodTarget (tripodLengths ell) u

theorem tripod_laplacian_energy (ell : Fin 3 → ℝ) (hell : ∀ i,0 < ell i)
    (u : TripodVertex → ℝ) :
    Envelope.potentialEnergy tripodSource tripodTarget (tripodLengths ell) u =
      ∑ v : TripodVertex,u v*tripodLaplacian ell u v := by
  exact Envelope.laplacian_energy tripodSource tripodTarget (tripodLengths ell)
    (fun e : TripodEdge => (hell e.1).ne') u

end ArithCoh.Parshin.PrymCoverDiagnostics
