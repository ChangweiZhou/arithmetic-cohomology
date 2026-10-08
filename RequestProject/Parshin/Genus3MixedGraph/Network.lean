import RequestProject.Parshin.PrymCommonCover.GraphEnergy

/-! The explicit mixed 24-vertex, 96-edge polarized network. Its geometric
identification with an admissible cover of curves is not asserted. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.Genus3MixedGraph
open Envelope PrymCommonCover

abbrev AIndex := Fin 2 × Fin 4
abbrev BIndex := Fin 2 × Fin 8
abbrev Vertex := Sum AIndex BIndex
abbrev Edge := Sum (Fin 4 × Fin 8) (Fin 2 × Fin 4 × Fin 8)

def src : Edge → Vertex
  | Sum.inl (u, _) => Sum.inl (0, u)
  | Sum.inr (s, u, _) => Sum.inl (s, u)

def dst : Edge → Vertex
  | Sum.inl (u, _) => Sum.inl (1, u)
  | Sum.inr (s, _, v) => Sum.inr (s, v)

def lengths (x y : ℝ) : Edge → ℝ
  | Sum.inl _ => x / 2
  | Sum.inr _ => y

def lap (x y : ℝ) (f : Vertex → ℝ) : Vertex → ℝ :=
  laplacian src dst (lengths x y) f

def vertexGenus : Vertex → ℕ
  | Sum.inl _ => 5
  | Sum.inr _ => 1

def valence (v : Vertex) : ℕ :=
  ∑ e : Edge, ((if src e = v then 1 else 0) + (if dst e = v then 1 else 0))

def canonicalWeight : Vertex → ℕ
  | Sum.inl _ => 24
  | Sum.inr _ => 4

theorem vertex_card : Fintype.card Vertex = 24 := by decide
theorem edge_card : Fintype.card Edge = 96 := by decide

theorem valence_A : ∀ a : AIndex, valence (Sum.inl a) = 16 := by decide +kernel
theorem valence_B : ∀ b : BIndex, valence (Sum.inr b) = 4 := by decide +kernel

theorem canonicalWeight_formula (v : Vertex) :
    canonicalWeight v = 2 * vertexGenus v - 2 + valence v := by
  cases v with
  | inl a => rw [valence_A]; rfl
  | inr b => rw [valence_B]; rfl

theorem vertexGenus_sum : (∑ v : Vertex, vertexGenus v) = 56 := by
  norm_num [Fintype.sum_sum_type, Fintype.sum_prod_type, vertexGenus]

theorem canonicalWeight_sum : (∑ v : Vertex, canonicalWeight v) = 256 := by
  norm_num [Fintype.sum_sum_type, Fintype.sum_prod_type, canonicalWeight]

def Adj (v w : Vertex) : Prop :=
  ∃ e : Edge, (src e = v ∧ dst e = w) ∨ (src e = w ∧ dst e = v)

private theorem bridge_adj (s : Fin 2) (u : Fin 4) (v : Fin 8) :
    Adj (Sum.inl (s,u)) (Sum.inr (s,v)) :=
  ⟨Sum.inr (s,u,v), Or.inl ⟨rfl,rfl⟩⟩

private theorem adjacent_symm {v w : Vertex} (h : Adj v w) : Adj w v := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,h.symm⟩

private theorem path_to_origin (v : Vertex) :
    Relation.ReflTransGen Adj v (Sum.inl (0,0)) := by
  have ha (s : Fin 2) (u : Fin 4) :
      Relation.ReflTransGen Adj (Sum.inl (s,u)) (Sum.inl (s,0)) :=
    (Relation.ReflTransGen.single (bridge_adj s u 0)).trans
      (Relation.ReflTransGen.single (adjacent_symm (bridge_adj s 0 0)))
  have hs (s : Fin 2) :
      Relation.ReflTransGen Adj (Sum.inl (s,0)) (Sum.inl (0,0)) := by
    fin_cases s
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        ⟨Sum.inl (0,0), Or.inr ⟨rfl,rfl⟩⟩
  cases v with
  | inl a => exact (ha a.1 a.2).trans (hs a.1)
  | inr b => exact (Relation.ReflTransGen.single
      (adjacent_symm (bridge_adj b.1 0 b.2))).trans (hs b.1)

theorem connected (v w : Vertex) : Relation.ReflTransGen Adj v w := by
  apply (path_to_origin v).trans
  exact Relation.ReflTransGen.symmetric (fun _ _ => adjacent_symm) (path_to_origin w)

/-- Euler's connected multigraph count; connectedness is proved above. -/
def firstBetti : ℕ := Fintype.card Edge + 1 - Fintype.card Vertex
def weightedGenus : ℕ := firstBetti + ∑ v : Vertex, vertexGenus v

theorem firstBetti_value : firstBetti = 73 := by decide
theorem weightedGenus_value : weightedGenus = 129 := by
  rw [weightedGenus, firstBetti_value, vertexGenus_sum]

def localDegree : Vertex → ℕ
  | Sum.inl _ => 8
  | Sum.inr _ => 4

def expansion : Edge → ℕ
  | Sum.inl _ => 2
  | Sum.inr _ => 1

/-- Two loop darts are distinguished: four of the eight parallel edges
project forward and four backward. Forgetting this orientation would give
an incorrect harmonicity assertion. Direction 2 is the bridge dart. -/
def directionMatches (v : Vertex) (e : Edge) (d : Fin 3) : Prop :=
  (src e = v ∨ dst e = v) ∧ match e, v with
  | Sum.inl (_,k), Sum.inl (s,_) =>
      d = (if (s = 0 ↔ k.val < 4) then 0 else 1)
  | Sum.inr _, _ => d = 2
  | _, _ => False

instance (v : Vertex) (e : Edge) (d : Fin 3) : Decidable (directionMatches v e d) :=
  by unfold directionMatches; cases e <;> cases v <;> infer_instance

def directionDegree (v : Vertex) (d : Fin 3) : ℕ :=
  ∑ e : Edge, if directionMatches v e d then expansion e else 0

theorem harmonic_A : ∀ a : AIndex, ∀ d : Fin 3,
    directionDegree (Sum.inl a) d = 8 := by decide +kernel

theorem harmonic_B : ∀ b : BIndex, ∀ d : Fin 3,
    directionDegree (Sum.inr b) d = if d = 2 then 4 else 0 := by decide +kernel

theorem generic_loop_degree : (∑ e : Fin 4 × Fin 8, expansion (Sum.inl e)) = 64 := by decide
theorem generic_bridge_degree : (∑ e : Fin 2 × Fin 4 × Fin 8,
    expansion (Sum.inr e)) = 64 := by decide

theorem canonical_pullback_A (a : AIndex) :
    canonicalWeight (Sum.inl a) = localDegree (Sum.inl a) * 3 := rfl
theorem canonical_pullback_B (b : BIndex) :
    canonicalWeight (Sum.inr b) = localDegree (Sum.inr b) * 1 := rfl

theorem lengths_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (e : Edge) :
    0 < lengths x y e := by cases e <;> simp [lengths] <;> positivity

def delta (x y : ℝ) : ℝ := ∑ e : Edge, lengths x y e

theorem delta_value (x y : ℝ) : delta x y = 16*x + 64*y := by
  norm_num [delta, lengths, Fintype.sum_sum_type, Fintype.sum_prod_type]
  ring

end ArithCoh.Parshin.Genus3MixedGraph
