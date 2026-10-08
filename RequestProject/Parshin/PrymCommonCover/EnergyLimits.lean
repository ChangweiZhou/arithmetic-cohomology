import RequestProject.Parshin.PrymCommonCover.GraphCover
import Mathlib.Topology.Order.OrderClosed

/-!
Continuous consumers for the common-cover paper, §5.

The finite electrical systems and simple paths are actual data. Continuous
resistance-kernel approximation supplies convergence of energies and, for
the full diameter chain, convergence of the actual finite resistance
diameters. Neither a final energy bound nor the desired cover-scaling
identity is an input. Construction of dense equivariant subdivisions of
an actual metrized graph and its probability measures remains a standard
geometric/measure-theoretic realization obligation.

Actual admissible measures, weak Poisson identifications, and concrete
harmonic cover instances are not constructed here. In particular the
banana-to-loop instance must orient sixteen of the thirty-two edges each
way to satisfy the directional harmonicity fields; the all-one-way
orientation used for the separate electrical calculations has the same
orientation-invariant energy but is not itself that cover instance.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCommonCover

theorem finiteProbability_nonempty {V : Type*} [Fintype V]
    (μ : FiniteProbability V) : Nonempty V := by
  classical
  by_contra h
  letI : IsEmpty V := not_nonempty_iff.mp h
  have hm := μ.mass_one
  simp at hm

/-- The actual probability energy in one atomic electrical stage. -/
def atomicStageEnergy {energy length : ℝ}
    (A : AtomicGraphApproximation energy length) (n : ℕ) : ℝ := by
  letI : Fintype (A.Vertex n) := A.vertexFintype n
  letI : Fintype (A.Edge n) := A.edgeFintype n
  letI : DecidableEq (A.Vertex n) := A.vertexDecidableEq n
  letI : DecidableEq (A.Edge n) := A.edgeDecidableEq n
  exact (A.poisson n).probabilityEnergy (A.μ n) (A.ν n)

/-- The diameter is computed from each stage's actual unit-current
solutions. Nonemptiness follows from its actual probability mass. -/
def atomicStageResistanceDiameter {energy length : ℝ}
    (A : AtomicGraphApproximation energy length) (n : ℕ) : ℝ := by
  letI : Fintype (A.Vertex n) := A.vertexFintype n
  letI : Fintype (A.Edge n) := A.edgeFintype n
  letI : DecidableEq (A.Vertex n) := A.vertexDecidableEq n
  letI : DecidableEq (A.Edge n) := A.edgeDecidableEq n
  letI : Nonempty (A.Vertex n) := finiteProbability_nonempty (A.μ n)
  exact (A.poisson n).resistanceDiameter

theorem atomic_stage_diameter_bounds {energy length : ℝ}
    (A : AtomicGraphApproximation energy length) (n : ℕ) :
    0 ≤ atomicStageEnergy A n ∧
      atomicStageEnergy A n ≤
        atomicStageResistanceDiameter A n ∧
      atomicStageResistanceDiameter A n ≤ length := by
  letI : Fintype (A.Vertex n) := A.vertexFintype n
  letI : Fintype (A.Edge n) := A.edgeFintype n
  letI : DecidableEq (A.Vertex n) := A.vertexDecidableEq n
  letI : DecidableEq (A.Edge n) := A.edgeDecidableEq n
  letI : Nonempty (A.Vertex n) := finiteProbability_nonempty (A.μ n)
  obtain ⟨h₀, h₁, h₂⟩ := (A.poisson n).probabilityEnergy_diameter_totalLength
    (A.positive n) (A.μ n) (A.ν n) (A.path n) (A.starts n) (A.ends n)
  exact ⟨h₀, h₁, by simpa [A.length_preserved n, atomicStageResistanceDiameter] using h₂⟩

/-- The continuous resistance-diameter foundation is convergence of dense
subdivision diameters. Every finite diameter and energy is computed from
the already supplied finite electrical systems. -/
structure AtomicResistanceEnergyApproximation (energy diameter length : ℝ) where
  atomic : AtomicGraphApproximation energy length
  diameter_converges : Tendsto (fun n => atomicStageResistanceDiameter atomic n)
    atTop (𝓝 diameter)

theorem continuous_energy_diameter_totalLength {energy diameter length : ℝ}
    (A : AtomicResistanceEnergyApproximation energy diameter length) :
    0 ≤ energy ∧ energy ≤ diameter ∧ diameter ≤ length := by
  have hFinite := atomic_stage_diameter_bounds A.atomic
  exact ⟨ge_of_tendsto A.atomic.energy_converges
      (Eventually.of_forall fun n => (hFinite n).1),
    le_of_tendsto_of_tendsto A.atomic.energy_converges A.diameter_converges
      (Eventually.of_forall fun n => (hFinite n).2.1),
    le_of_tendsto A.diameter_converges
      (Eventually.of_forall fun n => (hFinite n).2.2)⟩

namespace FiniteGaloisEnergyStage

/-- Base energy of the actual pushed cover probability minus the actual
base probability, using the stage's actual unit Poisson system. -/
def baseEnergy (A : FiniteGaloisEnergyStage) : ℝ :=
  A.unitPoisson.probabilityEnergy (A.morphism.pushProbability A.coverProbability)
    A.baseProbability

theorem energy_eq_baseEnergy_div_degree (A : FiniteGaloisEnergyStage) :
    A.energy = A.baseEnergy / A.morphism.degree := by
  exact (A.deckData.normalized_cover_probability_energy A.positive
    A.unitPoisson A.coverUnitPoisson A.coverProbability A.baseProbability
    A.invariant A.path A.starts A.ends).1

theorem baseEnergy_bounds (A : FiniteGaloisEnergyStage) :
    0 ≤ A.baseEnergy ∧ A.baseEnergy ≤ A.baseLength :=
  A.unitPoisson.probabilityEnergy_le_totalLength A.positive
    (A.morphism.pushProbability A.coverProbability) A.baseProbability
    A.path A.starts A.ends

end FiniteGaloisEnergyStage

/-- Two-sided continuous kernel convergence. The original receipt already
contains actual finite Galois stages and convergence of cover energies.
The extra input is convergence of the actual base energies; the exact
limiting cover/base identity is proved, never stored as a field. -/
structure AtomicGaloisEnergyComparison (coverEnergy baseEnergy length degree : ℝ)
    extends AtomicGaloisEnergyApproximation coverEnergy length degree where
  base_energy_converges : Tendsto (fun n => (stage n).baseEnergy) atTop (𝓝 baseEnergy)

namespace AtomicGaloisEnergyComparison

variable {coverEnergy baseEnergy length degree : ℝ}
  (A : AtomicGaloisEnergyComparison coverEnergy baseEnergy length degree)

include A

theorem positive_degree : 0 < degree := by
  have hd := (A.stage 0).morphism.positive_degree
  simpa only [A.degree_preserved 0] using hd

/-- Exact continuous normalized energy scaling follows by uniqueness of
limits from each stage's already proved electrical identity. -/
theorem energy_eq_baseEnergy_div_degree : coverEnergy = baseEnergy / degree := by
  have hdiv : Tendsto (fun n => (A.stage n).baseEnergy / degree)
      atTop (𝓝 (baseEnergy / degree)) := A.base_energy_converges.div_const degree
  have hCover : Tendsto (fun n => (A.stage n).energy)
      atTop (𝓝 (baseEnergy / degree)) := by
    apply hdiv.congr'
    exact Eventually.of_forall (fun n => by
      change (A.stage n).baseEnergy / degree = (A.stage n).energy
      rw [(A.stage n).energy_eq_baseEnergy_div_degree, A.degree_preserved n])
  exact tendsto_nhds_unique A.energy_converges hCover

theorem base_energy_bounds : 0 ≤ baseEnergy ∧ baseEnergy ≤ length := by
  have hFinite : ∀ n, 0 ≤ (A.stage n).baseEnergy ∧ (A.stage n).baseEnergy ≤ length := by
    intro n
    obtain ⟨h₀, h₁⟩ := (A.stage n).baseEnergy_bounds
    exact ⟨h₀, by simpa only [A.length_preserved n] using h₁⟩
  exact ⟨ge_of_tendsto A.base_energy_converges
      (Eventually.of_forall fun n => (hFinite n).1),
    le_of_tendsto A.base_energy_converges
      (Eventually.of_forall fun n => (hFinite n).2)⟩

/-- Full continuous conclusion of the normalized cover theorem. Bounds on
both energies and their exact relation are all deductions. -/
theorem exact_identity_and_bounds :
    coverEnergy = baseEnergy / degree ∧
    0 ≤ baseEnergy ∧ baseEnergy ≤ length ∧
    0 ≤ coverEnergy ∧ coverEnergy ≤ length / degree := by
  obtain ⟨h₀, h₁⟩ := A.base_energy_bounds
  have hIdentity := A.energy_eq_baseEnergy_div_degree
  exact ⟨hIdentity, h₀, h₁, by rw [hIdentity]; exact div_nonneg h₀ A.positive_degree.le,
    by rw [hIdentity]; exact div_le_div_of_nonneg_right h₁ A.positive_degree.le⟩

end AtomicGaloisEnergyComparison

end ArithCoh.Parshin.PrymCommonCover
