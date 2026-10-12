import RequestProject.DRR.Noether.MumfordSectionBridge
import RequestProject.DRR.Noether.Boundary

/-!
# Finite nodal boundary lattice is the actual discriminant divisor lattice

This closes the finite divisor assembly in CP2 for a *finite collection*
of specified height-one places with multiplicities. The individual factors
are the repo's existing Noether.primeCorrection, not new arbitrary lines.
Repeated nodes over a prime add their thickness/residue-degree exponents.

The identification of these local-model nodes and multiplicities with
the original scheme's global cotangent-complex correction is still open.
The canonical Mumford generic section and its orders also remain open.
-/

set_option autoImplicit false
noncomputable section

open NumberField ArithCoh.Parshin ArithCoh.Mumford
open IsDedekindDomain FractionalIdeal
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

/-- The divisor-ideal map is multiplicative on divisor addition. -/
private theorem node_divisorIdeal_add
    (d e : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    divisorIdeal K (d + e) = divisorIdeal K d * divisorIdeal K e := by
  unfold divisorIdeal
  apply Finsupp.prod_add_index'
  · intro v
    simp
  · intro v m n
    exact zpow_add₀ (a := (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K))
      (coeIdeal_ne_zero.mpr v.ne_bot) m n

/-- A one-place divisor is precisely a power of that prime ideal. -/
private theorem node_divisorIdeal_single
    (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    divisorIdeal K (Finsupp.single v n) =
      ((v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ n) := by
  unfold divisorIdeal
  exact Finsupp.prod_single_index (by simp)

/-- Finite node divisors become the product of their local ideal factors. -/
private theorem node_divisorIdeal_finsetSum
    {Z : Type*} (s : Finset Z)
    (d : Z → HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    divisorIdeal K (∑ z ∈ s, d z) = ∏ z ∈ s, divisorIdeal K (d z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divisorIdeal]
  | @insert z s hz ih =>
      rw [Finset.sum_insert hz, node_divisorIdeal_add, Finset.prod_insert hz, ih]

/-- The discriminant of a finite multiset of nodes, allowing repeated places.
The multiplicity n(z) specializes to thickness(z) * residueDegree(z). -/
noncomputable def nodeDiscriminantDivisor
    {Z : Type*} [Fintype Z]
    (v : Z → HeightOneSpectrum (𝓞 K)) (n : Z → ℕ) :
    HeightOneSpectrum (𝓞 K) →₀ ℤ :=
  ∑ z : Z, Finsupp.single (v z) (n z : ℤ)

/-- The original Noether.primeCorrection factors with their actual
fractional lattices, tensored over all nodes. -/
noncomputable def nodeBoundaryLine
    {Z : Type*} [Fintype Z]
    (v : Z → HeightOneSpectrum (𝓞 K)) (n : Z → ℕ) :
    MetrizedFractionalLine K :=
  MetrizedFractionalLine.finiteTensor
    (fun z => primeCorrection (v z).asIdeal (v z).ne_bot (n z))

/-- **CP2 finite-line milestone.** The *actual* finite tensor product
of Noether prime-correction lattices is precisely O(Delta), with
Delta = sum_z n(z)[v(z)]. This handles collisions v(z)=v(z'). -/
theorem nodeBoundaryLine_lattice
    {Z : Type*} [Fintype Z]
    (v : Z → HeightOneSpectrum (𝓞 K)) (n : Z → ℕ) :
    (nodeBoundaryLine v n).lattice =
      divisorIdeal K (-(nodeDiscriminantDivisor v n)) := by
  have hneg :
      -(nodeDiscriminantDivisor v n) =
        ∑ z : Z, Finsupp.single (v z) (-(n z : ℤ)) := by
    simp [nodeDiscriminantDivisor, Finset.sum_neg_distrib]
  change (∏ z : Z,
      (((v z).asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ n z) =
      divisorIdeal K (-(nodeDiscriminantDivisor v n))
  rw [hneg, node_divisorIdeal_finsetSum]
  apply Finset.prod_congr rfl
  intro z hz
  rw [node_divisorIdeal_single]
  simp only [zpow_neg, zpow_natCast, inv_pow]

/-- Independent arithmetic-degree calculation for the same genuine
finite product of local prime corrections. -/
theorem nodeBoundaryLine_degree
    {Z : Type*} [Fintype Z]
    (v : Z → HeightOneSpectrum (𝓞 K)) (n : Z → ℕ) :
    (nodeBoundaryLine v n).degree =
      ∑ z : Z, (n z : ℝ) *
        Real.log (Nat.card (𝓞 K ⧸ (v z).asIdeal)) := by
  unfold nodeBoundaryLine
  rw [MetrizedFractionalLine.finiteTensor_degree]
  exact Finset.sum_congr rfl (fun z _ =>
    primeCorrection_degree (v z).asIdeal (v z).ne_bot (n z))

/-- The finite boundary identification is no longer an hBoundary premise.
Only the actual generic Mumford section and its geometric local orders
remain as inputs, and the infinite-place norm defect is retained. -/
theorem noether_degree_of_node_section_orders
    {Z : Type*} [Fintype Z]
    (lambda kappa : MetrizedFractionalLine K)
    (v : Z → HeightOneSpectrum (𝓞 K)) (n : Z → ℕ)
    (c : K) (hc : c ≠ 0)
    (hOrders : ∀ p : HeightOneSpectrum (𝓞 K),
      sectionOrd K p (lineSpan
        ((uncorrectedMumfordIdeal lambda kappa :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K)) c =
            nodeDiscriminantDivisor v n p) :
    12 * lambda.degree =
      kappa.degree +
      (∑ z : Z, (n z : ℝ) *
        Real.log (Nat.card (𝓞 K ⧸ (v z).asIdeal))) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        infiniteDefect (lambda.tensorPower 12) (kappa.tensor (nodeBoundaryLine v n))
          c⁻¹ w := by
  have h := noether_degree_of_mumford_section_orders
    lambda kappa (nodeBoundaryLine v n)
    (nodeDiscriminantDivisor v n) c hc
    (nodeBoundaryLine_lattice v n) hOrders
  rw [nodeBoundaryLine_degree] at h
  exact h

/-- If the original Mumford comparison has the *actual* normalized
infinite-place metrics, the degree identity becomes exact. -/
theorem noether_degree_of_node_section_isometry
    {Z : Type*} [Fintype Z]
    (lambda kappa : MetrizedFractionalLine K)
    (v : Z → HeightOneSpectrum (𝓞 K)) (n : Z → ℕ)
    (c : K) (hc : c ≠ 0)
    (hOrders : ∀ p : HeightOneSpectrum (𝓞 K),
      sectionOrd K p (lineSpan
        ((uncorrectedMumfordIdeal lambda kappa :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K)) c =
            nodeDiscriminantDivisor v n p)
    (hMetric : ∀ w : InfinitePlace K,
      Real.log (w (c⁻¹)) + kappa.logMetric w +
        (nodeBoundaryLine v n).logMetric w = 12 * lambda.logMetric w) :
    12 * lambda.degree =
      kappa.degree +
      (∑ z : Z, (n z : ℝ) *
        Real.log (Nat.card (𝓞 K ⧸ (v z).asIdeal))) := by
  have h := noether_degree_of_mumford_section_isometry
    lambda kappa (nodeBoundaryLine v n)
    (nodeDiscriminantDivisor v n) c hc
    (nodeBoundaryLine_lattice v n) hOrders hMetric
  rw [nodeBoundaryLine_degree] at h
  exact h

end ArithCoh.DRR.Noether
