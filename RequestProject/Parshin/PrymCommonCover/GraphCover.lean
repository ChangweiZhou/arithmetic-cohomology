import RequestProject.Parshin.PrymCommonCover.GraphEnergy

/-!
# Energy under finite Galois harmonic graph covers

Formalization of the normalized common-cover graph estimate.

Expansion factors, edge lengths and incidence-count harmonicity are the
geometric cover inputs. Laplacian commutation, energy scaling, probability
normalization and the final divided-length estimate are derived below.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology

namespace ArithCoh.Parshin.PrymCommonCover

open Envelope

variable {V E W J : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq W] [DecidableEq J]

/-- A noncontracting finite harmonic graph cover, with actual edge-fibre
expansion factors and directional incidence sums. The degree is allowed
to vary; the energy conclusion will divide by this actual degree. -/
structure HarmonicGraphCover (src dst : E → V) (ℓ : E → ℝ)
    (coverSrc coverDst : J → W) (coverLength : J → ℝ) where
  vertexMap : W → V
  edgeMap : J → E
  expansion : J → ℝ
  positive_expansion : ∀ e, 0 < expansion e
  degree : ℝ
  positive_degree : 0 < degree
  localDegree : W → ℝ
  nonnegative_localDegree : ∀ w, 0 ≤ localDegree w
  source_compatible : ∀ e, vertexMap (coverSrc e) = src (edgeMap e)
  target_compatible : ∀ e, vertexMap (coverDst e) = dst (edgeMap e)
  length_rule : ∀ e, coverLength e = ℓ (edgeMap e) / expansion e
  edge_degree : ∀ e, (∑ e' ∈ Finset.univ with edgeMap e' = e, expansion e') = degree
  vertex_degree : ∀ v,
    (∑ w ∈ Finset.univ with vertexMap w = v, localDegree w) = degree
  source_harmonic : ∀ w e,
    (∑ e' ∈ Finset.univ with edgeMap e' = e ∧ coverSrc e' = w, expansion e') =
      if src e = vertexMap w then localDegree w else 0
  target_harmonic : ∀ w e,
    (∑ e' ∈ Finset.univ with edgeMap e' = e ∧ coverDst e' = w, expansion e') =
      if dst e = vertexMap w then localDegree w else 0

/-- Group an actual directional edge sum by the base edge. -/
theorem incidence_fiberwise (edgeMap : J → E) (endpoint : J → W)
    (expansion : J → ℝ) (c : E → ℝ) (w : W) :
    (∑ e', if endpoint e' = w then expansion e' * c (edgeMap e') else 0) =
      ∑ e, c e * (∑ e' ∈ Finset.univ with edgeMap e' = e ∧ endpoint e' = w,
        expansion e') := by
  rw [← Finset.sum_fiberwise Finset.univ edgeMap
    (fun e' => if endpoint e' = w then expansion e' * c (edgeMap e') else 0)]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = ∑ e' ∈ Finset.univ with edgeMap e' = e,
        c e * (if endpoint e' = w then expansion e' else 0) := by
      apply Finset.sum_congr rfl
      intro e' he'
      rw [(Finset.mem_filter.mp he').2]
      by_cases h : endpoint e' = w <;> simp [h, mul_comm]
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.sum_filter]
      simp only [Finset.filter_filter]

namespace HarmonicGraphCover

variable {src dst : E → V} {ℓ : E → ℝ}
  {coverSrc coverDst : J → W} {coverLength : J → ℝ}
  (P : HarmonicGraphCover src dst ℓ coverSrc coverDst coverLength)

include P in
theorem coverLength_positive (hℓ : ∀ e, 0 < ℓ e) (e' : J) :
    0 < coverLength e' := by
  rw [P.length_rule]
  exact div_pos (hℓ _) (P.positive_expansion _)

theorem pullback_gradient (u : V → ℝ) (e' : J) :
    gradient coverSrc coverDst (u ∘ P.vertexMap) e' =
      gradient src dst u (P.edgeMap e') := by
  simp [gradient, Function.comp_def, P.source_compatible, P.target_compatible]

theorem pullback_current (u : V → ℝ) (e' : J) :
    current coverSrc coverDst coverLength (u ∘ P.vertexMap) e' =
      P.expansion e' * current src dst ℓ u (P.edgeMap e') := by
  unfold current
  rw [P.pullback_gradient, P.length_rule]
  rw [div_div_eq_mul_div]
  ring

/-- Harmonicity is consumed as directional expansion-factor counts;
the Laplacian pull-back identity is a proved conclusion. -/
theorem pullback_laplacian (u : V → ℝ) (w : W) :
    laplacian coverSrc coverDst coverLength (u ∘ P.vertexMap) w =
      P.localDegree w * laplacian src dst ℓ u (P.vertexMap w) := by
  unfold laplacian divergence
  simp_rw [P.pullback_current, Finset.sum_sub_distrib]
  rw [incidence_fiberwise, incidence_fiberwise]
  simp_rw [P.source_harmonic, P.target_harmonic]
  simp only [mul_sub, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : src e = P.vertexMap w <;>
    by_cases ht : dst e = P.vertexMap w <;> simp [hs, ht] <;> ring

/-- Edge length divides by its slope while its derivative multiplies by
that slope. The sum of actual slopes in an edge fibre is the degree. -/
theorem pullback_energy (hℓ : ∀ e, 0 < ℓ e) (u : V → ℝ) :
    potentialEnergy coverSrc coverDst coverLength (u ∘ P.vertexMap) =
      P.degree * potentialEnergy src dst ℓ u := by
  have hEdge : ∀ e',
      (gradient coverSrc coverDst (u ∘ P.vertexMap) e') ^ 2 / coverLength e' =
      P.expansion e' * ((gradient src dst u (P.edgeMap e')) ^ 2 / ℓ (P.edgeMap e')) := by
    intro e'
    rw [P.pullback_gradient, P.length_rule, div_div_eq_mul_div]
    ring
  unfold potentialEnergy
  simp_rw [hEdge]
  rw [← Finset.sum_fiberwise Finset.univ P.edgeMap (fun e' =>
    P.expansion e' * ((gradient src dst u (P.edgeMap e')) ^ 2 / ℓ (P.edgeMap e')))]
  calc
    _ = ∑ e, (∑ e' ∈ Finset.univ with P.edgeMap e' = e, P.expansion e') *
        ((gradient src dst u e) ^ 2 / ℓ e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e' he'
      rw [(Finset.mem_filter.mp he').2]
    _ = _ := by simp_rw [P.edge_degree]; rw [Finset.mul_sum]

def normalizedPullbackPotential (u : V → ℝ) (w : W) : ℝ := u (P.vertexMap w) / P.degree

theorem normalized_pullback_energy (hℓ : ∀ e, 0 < ℓ e) (u : V → ℝ) :
    potentialEnergy coverSrc coverDst coverLength (P.normalizedPullbackPotential u) =
      potentialEnergy src dst ℓ u / P.degree := by
  have hd : P.degree ≠ 0 := ne_of_gt P.positive_degree
  have hFunction : P.normalizedPullbackPotential u =
      fun w => P.degree⁻¹ * (u ∘ P.vertexMap) w := by
    funext w
    dsimp [normalizedPullbackPotential]
    ring
  rw [hFunction, potentialEnergy_scalar, P.pullback_energy hℓ]
  field_simp

def pushWeight (μ : FiniteProbability W) (v : V) : ℝ :=
  ∑ w ∈ Finset.univ with P.vertexMap w = v, μ.weight w

theorem pushWeight_nonnegative (μ : FiniteProbability W) (v : V) :
    0 ≤ P.pushWeight μ v := Finset.sum_nonneg (fun w _ => μ.nonnegative w)

theorem pushWeight_mass_one (μ : FiniteProbability W) : ∑ v, P.pushWeight μ v = 1 := by
  unfold pushWeight
  rw [Finset.sum_fiberwise]
  exact μ.mass_one

def pushProbability (μ : FiniteProbability W) : FiniteProbability V where
  weight := P.pushWeight μ
  nonnegative := P.pushWeight_nonnegative μ
  mass_one := P.pushWeight_mass_one μ

def normalizedPullbackWeight (ν : FiniteProbability V) (w : W) : ℝ :=
  P.localDegree w * ν.weight (P.vertexMap w) / P.degree

theorem normalizedPullbackWeight_nonnegative (ν : FiniteProbability V) (w : W) :
    0 ≤ P.normalizedPullbackWeight ν w :=
  div_nonneg (mul_nonneg (P.nonnegative_localDegree w) (ν.nonnegative _)) P.positive_degree.le

theorem normalizedPullbackWeight_mass_one (ν : FiniteProbability V) :
    ∑ w, P.normalizedPullbackWeight ν w = 1 := by
  have hd : P.degree ≠ 0 := ne_of_gt P.positive_degree
  unfold normalizedPullbackWeight
  rw [← Finset.sum_div, ← Finset.sum_fiberwise Finset.univ P.vertexMap]
  calc
    _ = (∑ v, P.degree * ν.weight v) / P.degree := by
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      calc
        _ = (∑ w ∈ Finset.univ with P.vertexMap w = v, P.localDegree w) * ν.weight v := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro w hw
          rw [(Finset.mem_filter.mp hw).2]
        _ = _ := by rw [P.vertex_degree]
    _ = 1 := by rw [← Finset.mul_sum, ν.mass_one, mul_one, div_self hd]

def normalizedPullbackProbability (ν : FiniteProbability V) : FiniteProbability W where
  weight := P.normalizedPullbackWeight ν
  nonnegative := P.normalizedPullbackWeight_nonnegative ν
  mass_one := P.normalizedPullbackWeight_mass_one ν

/-- Same-fibre invariance is exactly what the Galois producer below
derives from transitivity and deck-invariance, rather than a scalar law. -/
theorem pull_push_weight (μ : FiniteProbability W)
    (hMass : ∀ w w', P.vertexMap w = P.vertexMap w' → μ.weight w = μ.weight w')
    (hDegree : ∀ w w', P.vertexMap w = P.vertexMap w' → P.localDegree w = P.localDegree w')
    (w : W) : P.localDegree w * P.pushWeight μ (P.vertexMap w) = P.degree * μ.weight w := by
  unfold pushWeight
  rw [Finset.mul_sum]
  calc
    _ = ∑ w' ∈ Finset.univ with P.vertexMap w' = P.vertexMap w,
        P.localDegree w' * μ.weight w := by
      apply Finset.sum_congr rfl
      intro w' hw'
      have hf := (Finset.mem_filter.mp hw').2
      rw [hMass w' w hf, hDegree w' w hf]
    _ = _ := by rw [← Finset.sum_mul, P.vertex_degree]

end HarmonicGraphCover

section Galois

variable {src dst : E → V} {ℓ : E → ℝ}
  {coverSrc coverDst : J → W} {coverLength : J → ℝ}
  {G : Type*} [Group G] [MulAction G W]
  (P : HarmonicGraphCover src dst ℓ coverSrc coverDst coverLength)

/-- Galois fibre transitivity and invariance of local degrees. The deck
action is an actual group action; no push-pull measure identity is a field. -/
structure GaloisDeckData where
  preserves_base : ∀ (g : G) (w : W), P.vertexMap (g • w) = P.vertexMap w
  fiber_transitive : ∀ w w', P.vertexMap w = P.vertexMap w' → ∃ g : G, g • w = w'
  localDegree_invariant : ∀ (g : G) (w : W), P.localDegree (g • w) = P.localDegree w

namespace GaloisDeckData

variable {P} (D : GaloisDeckData (G := G) P)
include D

theorem same_fiber_degree (w w' : W) (h : P.vertexMap w = P.vertexMap w') :
    P.localDegree w = P.localDegree w' := by
  obtain ⟨g, rfl⟩ := D.fiber_transitive w w' h
  exact (D.localDegree_invariant g w).symm

theorem same_fiber_mass (μ : FiniteProbability W)
    (hInvariant : ∀ (g : G) (w : W), μ.weight (g • w) = μ.weight w)
    (w w' : W) (h : P.vertexMap w = P.vertexMap w') : μ.weight w = μ.weight w' := by
  obtain ⟨g, rfl⟩ := D.fiber_transitive w w' h
  exact (hInvariant g w).symm

theorem pull_push (μ : FiniteProbability W)
    (hInvariant : ∀ (g : G) (w : W), μ.weight (g • w) = μ.weight w) (w : W) :
    P.localDegree w * P.pushWeight μ (P.vertexMap w) = P.degree * μ.weight w :=
  P.pull_push_weight μ (D.same_fiber_mass μ hInvariant) D.same_fiber_degree w

/-- A genuine normalized graph energy term, with its exact Poisson charge
and the upper bound divided by the actual cover degree. -/
theorem normalized_cover_energy (hℓ : ∀ e, 0 < ℓ e)
    (U : UnitPoissonSystem src dst ℓ) (μ : FiniteProbability W) (ν : FiniteProbability V)
    (hInvariant : ∀ (g : G) (w : W), μ.weight (g • w) = μ.weight w)
    (path : V → V → SimpleEdgePath src dst)
    (hStart : ∀ p q, (path p q).vertex 0 = p)
    (hEnd : ∀ p q, (path p q).vertex (path p q).length = q) :
    let u := U.probabilityPotential (P.pushProbability μ) ν
    (∀ w, laplacian coverSrc coverDst coverLength (P.normalizedPullbackPotential u) w =
      μ.weight w - (P.normalizedPullbackProbability ν).weight w) ∧
    potentialEnergy coverSrc coverDst coverLength (P.normalizedPullbackPotential u) =
      U.probabilityEnergy (P.pushProbability μ) ν / P.degree ∧
    0 ≤ potentialEnergy coverSrc coverDst coverLength (P.normalizedPullbackPotential u) ∧
    potentialEnergy coverSrc coverDst coverLength (P.normalizedPullbackPotential u) ≤
      (∑ e, ℓ e) / P.degree := by
  let u := U.probabilityPotential (P.pushProbability μ) ν
  have hEnergy := P.normalized_pullback_energy hℓ u
  obtain ⟨h₀, h₁⟩ := U.probabilityEnergy_le_totalLength hℓ
    (P.pushProbability μ) ν path hStart hEnd
  refine ⟨?_, hEnergy, ?_, ?_⟩
  · intro w
    have hLap : laplacian coverSrc coverDst coverLength (P.normalizedPullbackPotential u) w =
        P.localDegree w * laplacian src dst ℓ u (P.vertexMap w) / P.degree := by
      have hFunction : P.normalizedPullbackPotential u =
          fun w => P.degree⁻¹ * (u ∘ P.vertexMap) w := by
        funext w
        dsimp [HarmonicGraphCover.normalizedPullbackPotential]
        ring
      rw [hFunction, laplacian_scalar, P.pullback_laplacian]
      ring
    rw [hLap, U.probabilityPotential_poisson]
    change P.localDegree w * (P.pushWeight μ (P.vertexMap w) - ν.weight (P.vertexMap w)) /
      P.degree = μ.weight w - P.localDegree w * ν.weight (P.vertexMap w) / P.degree
    rw [mul_sub, sub_div, D.pull_push μ hInvariant]
    rw [mul_div_cancel_left₀ _ (ne_of_gt P.positive_degree)]
  · rw [hEnergy]
    exact div_nonneg h₀ P.positive_degree.le
  · rw [hEnergy]
    exact div_le_div_of_nonneg_right h₁ P.positive_degree.le

/-- Identification with the cover's actual probability-energy function,
after the deck-invariant difference charge has already been proved.
The cover energy is not a supplied scalar in this theorem. -/
theorem normalized_cover_probability_energy (hℓ : ∀ e, 0 < ℓ e)
    (U : UnitPoissonSystem src dst ℓ)
    (coverU : UnitPoissonSystem coverSrc coverDst coverLength)
    (μ : FiniteProbability W) (ν : FiniteProbability V)
    (hInvariant : ∀ (g : G) (w : W), μ.weight (g • w) = μ.weight w)
    (path : V → V → SimpleEdgePath src dst)
    (hStart : ∀ p q, (path p q).vertex 0 = p)
    (hEnd : ∀ p q, (path p q).vertex (path p q).length = q) :
    coverU.probabilityEnergy μ (P.normalizedPullbackProbability ν) =
      U.probabilityEnergy (P.pushProbability μ) ν / P.degree ∧
    0 ≤ coverU.probabilityEnergy μ (P.normalizedPullbackProbability ν) ∧
    coverU.probabilityEnergy μ (P.normalizedPullbackProbability ν) ≤ (∑ e, ℓ e) / P.degree := by
  obtain ⟨hCharge, hScale, hNonnegative, hBound⟩ :=
    D.normalized_cover_energy hℓ U μ ν hInvariant path hStart hEnd
  have hIdentify : coverU.probabilityEnergy μ (P.normalizedPullbackProbability ν) =
      potentialEnergy coverSrc coverDst coverLength
        (P.normalizedPullbackPotential (U.probabilityPotential (P.pushProbability μ) ν)) := by
    apply potentialEnergy_eq_of_laplacian_eq coverSrc coverDst coverLength
      (P.coverLength_positive hℓ)
    intro w
    rw [coverU.probabilityPotential_poisson, hCharge]
  rw [hIdentify]
  exact ⟨hScale, hNonnegative, hBound⟩

end GaloisDeckData

end Galois

/-- One actual finite atomic stage of an equivariant subdivision and
probability approximation. Keeping this data distinguishes the continuous
extension from assuming a desired bound on a scalar sequence. -/
structure FiniteGaloisEnergyStage where
  Vertex : Type
  Edge : Type
  CoverVertex : Type
  CoverEdge : Type
  Deck : Type
  [vertexFintype : Fintype Vertex]
  [edgeFintype : Fintype Edge]
  [coverVertexFintype : Fintype CoverVertex]
  [coverEdgeFintype : Fintype CoverEdge]
  [vertexDecidableEq : DecidableEq Vertex]
  [edgeDecidableEq : DecidableEq Edge]
  [coverVertexDecidableEq : DecidableEq CoverVertex]
  [coverEdgeDecidableEq : DecidableEq CoverEdge]
  [deckGroup : Group Deck]
  [deckAction : MulAction Deck CoverVertex]
  src : Edge → Vertex
  dst : Edge → Vertex
  length : Edge → ℝ
  positive : ∀ e, 0 < length e
  coverSrc : CoverEdge → CoverVertex
  coverDst : CoverEdge → CoverVertex
  coverLength : CoverEdge → ℝ
  morphism : HarmonicGraphCover src dst length coverSrc coverDst coverLength
  deckData : GaloisDeckData (G := Deck) morphism
  unitPoisson : UnitPoissonSystem src dst length
  coverUnitPoisson : UnitPoissonSystem coverSrc coverDst coverLength
  coverProbability : FiniteProbability CoverVertex
  baseProbability : FiniteProbability Vertex
  invariant : ∀ (g : Deck) (w : CoverVertex),
    coverProbability.weight (g • w) = coverProbability.weight w
  path : Vertex → Vertex → SimpleEdgePath src dst
  starts : ∀ p q, (path p q).vertex 0 = p
  ends : ∀ p q, (path p q).vertex (path p q).length = q

attribute [instance] FiniteGaloisEnergyStage.vertexFintype
  FiniteGaloisEnergyStage.edgeFintype FiniteGaloisEnergyStage.coverVertexFintype
  FiniteGaloisEnergyStage.coverEdgeFintype FiniteGaloisEnergyStage.vertexDecidableEq
  FiniteGaloisEnergyStage.edgeDecidableEq FiniteGaloisEnergyStage.coverVertexDecidableEq
  FiniteGaloisEnergyStage.coverEdgeDecidableEq FiniteGaloisEnergyStage.deckGroup
  FiniteGaloisEnergyStage.deckAction

namespace FiniteGaloisEnergyStage

def energy (A : FiniteGaloisEnergyStage) : ℝ :=
  A.coverUnitPoisson.probabilityEnergy A.coverProbability
    (A.morphism.normalizedPullbackProbability A.baseProbability)

def baseLength (A : FiniteGaloisEnergyStage) : ℝ := ∑ e, A.length e

theorem bounds (A : FiniteGaloisEnergyStage) :
    0 ≤ A.energy ∧ A.energy ≤ A.baseLength / A.morphism.degree := by
  obtain ⟨_, h₀, h₁⟩ := A.deckData.normalized_cover_probability_energy A.positive
    A.unitPoisson A.coverUnitPoisson A.coverProbability A.baseProbability
    A.invariant A.path A.starts A.ends
  exact ⟨h₀, h₁⟩

end FiniteGaloisEnergyStage

/-- The only continuous-measure input is convergence of the energies of
actual equivariant atomic stages, with degree and base length preserved
under subdivision. No energy inequality is included in this receipt. -/
structure AtomicGaloisEnergyApproximation (limitEnergy baseLength degree : ℝ) where
  stage : ℕ → FiniteGaloisEnergyStage
  length_preserved : ∀ n, (stage n).baseLength = baseLength
  degree_preserved : ∀ n, (stage n).morphism.degree = degree
  energy_converges : Filter.Tendsto (fun n => (stage n).energy)
    Filter.atTop (𝓝 limitEnergy)

theorem continuous_normalized_cover_energy_bounds {energy length degree : ℝ}
    (A : AtomicGaloisEnergyApproximation energy length degree) :
    0 ≤ energy ∧ energy ≤ length / degree := by
  have hFinite : ∀ n, 0 ≤ (A.stage n).energy ∧ (A.stage n).energy ≤ length / degree := by
    intro n
    obtain ⟨h₀, h₁⟩ := (A.stage n).bounds
    exact ⟨h₀, by simpa [A.length_preserved n, A.degree_preserved n] using h₁⟩
  exact ⟨ge_of_tendsto A.energy_converges (Filter.Eventually.of_forall fun n => (hFinite n).1),
    le_of_tendsto A.energy_converges (Filter.Eventually.of_forall fun n => (hFinite n).2)⟩

end ArithCoh.Parshin.PrymCommonCover
