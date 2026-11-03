module

public import RequestProject.DRR.Noether.MumfordIntegralNodeDescent
public import RequestProject.Mumford.CoprimeComparison

/-!
# CP1--CP3: a constructed generic section from coprime powered maps

Two *specified* integral powered comparisons with coprime exponents
determine a nonzero comparison scalar q by Bezout. The rational Mumford
section has the opposite orientation: c=q⁻¹. We prove the local orders
of that same c using the original Noether lattice and node divisor,
then produce the actual integral corrected-lattice linear equivalence.
The arithmetic degree retains its infinite-place norm defect.

The powered comparisons themselves are OPEN geometric inputs. Nothing
here constructs them from the original arithmetic surface, nor does
it identify arbitrary fractional-line inputs with geometric S4 or
norm-defined Deligne lines. There is no unconditional global Mumford
construction or Quillen isometry in this module.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NumberField IsDedekindDomain FractionalIdeal nonZeroDivisors
open ArithCoh.Mumford ArithCoh.Mumford.CriticalPath ArithCoh.Parshin
open scoped TensorProduct BigOperators

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

/-- A genuine scalar lattice comparison determines the exact local
order of its inverse section, rather than assuming the order equation. -/
theorem orders_of_integral_scalar
    (I H D : FractionalIdeal (𝓞 K)⁰ K) (hH : H ≠ 0)
    (q : K) (hq : q ≠ 0)
    (delta : HeightOneSpectrum (𝓞 K) →₀ ℤ)
    (hD : D = divisorIdeal K (-delta))
    (hMap : spanSingleton (𝓞 K)⁰ q * I = H * D) :
    ∀ p : HeightOneSpectrum (𝓞 K),
      sectionOrd K p
        (lineSpan ((I * H⁻¹ : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K) (1 : K)) (q⁻¹) = delta p := by
  intro p
  have hCoeff :
      coeffIdeal K
        (lineSpan ((I * H⁻¹ : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K) (1 : K)) (q⁻¹) =
        (I * H⁻¹) * spanSingleton (𝓞 K)⁰ q := by
    simpa only [smul_eq_mul, mul_one, inv_inv] using
      (coeffIdeal_rescale (I * H⁻¹) (s := (1 : K))
        one_ne_zero (q⁻¹) (inv_ne_zero hq))
  have hRatio :
      (I * H⁻¹) * spanSingleton (𝓞 K)⁰ q = D := by
    calc
      (I * H⁻¹) * spanSingleton (𝓞 K)⁰ q =
          (spanSingleton (𝓞 K)⁰ q * I) * H⁻¹ := by ac_rfl
      _ = (H * D) * H⁻¹ := by rw [hMap]
      _ = D * (H * H⁻¹) := by ac_rfl
      _ = D := by rw [mul_inv_cancel₀ hH, mul_one]
  calc
    sectionOrd K p
        (lineSpan ((I * H⁻¹ : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K) (1 : K)) (q⁻¹) =
          -count K p ((I * H⁻¹) * spanSingleton (𝓞 K)⁰ q) := by
        simp only [sectionOrd, hCoeff]
    _ = -count K p D := by rw [hRatio]
    _ = delta p := by rw [hD, count_divisorIdeal, Finsupp.neg_apply]; ring

/-- Two unpowered integral scalars carrying the SAME original determinant
lattice onto the SAME target differ by a base unit, as detected by their
principal fractional ideals. This does NOT force a sign, so it does not
establish a canonical geometric or metrized Mumford normalization. -/
theorem integral_comparison_scalar_unique_up_to_unit
    (I H D : FractionalIdeal (𝓞 K)⁰ K)
    (hI : I ≠ 0) (q r : K) (hq : q ≠ 0) (hr : r ≠ 0)
    (hMapQ : spanSingleton (𝓞 K)⁰ q * I = H * D)
    (hMapR : spanSingleton (𝓞 K)⁰ r * I = H * D) :
    spanSingleton (𝓞 K)⁰ (q * r⁻¹) = 1 := by
  have hspan :
      spanSingleton (𝓞 K)⁰ q = spanSingleton (𝓞 K)⁰ r := by
    calc
      spanSingleton (𝓞 K)⁰ q =
          (spanSingleton (𝓞 K)⁰ q * I) * I⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hI, mul_one]
      _ = (spanSingleton (𝓞 K)⁰ r * I) * I⁻¹ := by
            rw [hMapQ, hMapR]
      _ = spanSingleton (𝓞 K)⁰ r := by
            rw [mul_assoc, mul_inv_cancel₀ hI, mul_one]
  calc
    spanSingleton (𝓞 K)⁰ (q * r⁻¹) =
        spanSingleton (𝓞 K)⁰ q * spanSingleton (𝓞 K)⁰ r⁻¹ := by
          rw [spanSingleton_mul_spanSingleton]
    _ = spanSingleton (𝓞 K)⁰ r *
          (spanSingleton (𝓞 K)⁰ r)⁻¹ := by
            rw [hspan, spanSingleton_inv]
    _ = 1 := mul_inv_cancel₀ (spanSingleton_ne_zero_iff.mpr hr)

/-- The unpowered section constructed from the coprime powered scalars,
with the inverse orientation required by the original Noether line. -/
noncomputable def coprimeMumfordSection
    (m n : ℕ) (a b : K) : K := (coprimeScalar m n a b)⁻¹

theorem coprimeMumfordSection_ne_zero
    (m n : ℕ) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    coprimeMumfordSection m n a b ≠ 0 :=
  inv_ne_zero (coprimeScalar_ne_zero m n ha hb)

/-- The original rational section and its local-order theorem are now
OUTPUTS; neither c nor hOrders is supplied by the caller. The only
substantive hypotheses are the two explicit powered lattice maps. -/
theorem node_orders_of_coprime_powered_comparisons
    {Z : Type*} [Fintype Z]
    (lambda kappa : MetrizedFractionalLine K)
    (v : Z → HeightOneSpectrum (𝓞 K)) (mult : Z → ℕ)
    (m n : ℕ) (hcop : m.Coprime n)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : spanSingleton (𝓞 K)⁰ a * (lambda.lattice ^ 12) ^ m =
      (kappa.lattice * (nodeBoundaryLine v mult).lattice) ^ m)
    (hn : spanSingleton (𝓞 K)⁰ b * (lambda.lattice ^ 12) ^ n =
      (kappa.lattice * (nodeBoundaryLine v mult).lattice) ^ n) :
    ∀ p : HeightOneSpectrum (𝓞 K),
      sectionOrd K p
        (lineSpan ((uncorrectedMumfordIdeal lambda kappa :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K))
        (coprimeMumfordSection m n a b) =
        nodeDiscriminantDivisor v mult p := by
  have hI : lambda.lattice ^ 12 ≠ 0 := pow_ne_zero 12 lambda.lattice_ne_zero
  have hT : kappa.lattice * (nodeBoundaryLine v mult).lattice ≠ 0 :=
    mul_ne_zero kappa.lattice_ne_zero (nodeBoundaryLine v mult).lattice_ne_zero
  have hMap : spanSingleton (𝓞 K)⁰ (coprimeScalar m n a b) *
      (lambda.lattice ^ 12) =
        kappa.lattice * (nodeBoundaryLine v mult).lattice :=
    coprimeScalar_lattice hcop hI hT ha hb hm hn
  have hD := nodeBoundaryLine_lattice (K := K) v mult
  have hOrder := orders_of_integral_scalar
    (lambda.lattice ^ 12) kappa.lattice (nodeBoundaryLine v mult).lattice
    kappa.lattice_ne_zero (coprimeScalar m n a b)
    (coprimeScalar_ne_zero m n ha hb)
    (nodeDiscriminantDivisor v mult) hD hMap
  simpa only [uncorrectedMumfordIdeal, coprimeMumfordSection] using hOrder

/-- The constructed scalar yields an actual integral linear equivalence
of the original fixed-section corrected difference lattice. -/
noncomputable def node_integral_mumford_of_coprime_powered_comparisons
    {Z : Type*} [Fintype Z]
    (lambda kappa : MetrizedFractionalLine K)
    (v : Z → HeightOneSpectrum (𝓞 K)) (mult : Z → ℕ)
    (m n : ℕ) (hcop : m.Coprime n)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : spanSingleton (𝓞 K)⁰ a * (lambda.lattice ^ 12) ^ m =
      (kappa.lattice * (nodeBoundaryLine v mult).lattice) ^ m)
    (hn : spanSingleton (𝓞 K)⁰ b * (lambda.lattice ^ 12) ^ n =
      (kappa.lattice * (nodeBoundaryLine v mult).lattice) ^ n)
    (hTensor : Module.finrank K (K ⊗[K] Module.Dual K K) = 1) :
    correctedMumfordLine
      (uncorrectedMumfordIdeal lambda kappa *
        spanSingleton (𝓞 K)⁰
          ((coprimeMumfordSection m n a b)⁻¹))
      (coprimeMumfordSection m n a b)
      (nodeDiscriminantDivisor v mult) ≃ₗ[𝓞 K] (𝓞 K) :=
  original_mumford_integral_trivialization_of_node_orders
    lambda kappa v mult (coprimeMumfordSection m n a b)
    (coprimeMumfordSection_ne_zero m n a b ha hb) hTensor
    (node_orders_of_coprime_powered_comparisons
      lambda kappa v mult m n hcop a b ha hb hm hn)

/-- Arithmetic degree with the actual finite nodal correction, without
assuming the remaining analytic metric defect vanishes. -/
theorem noether_degree_of_coprime_powered_node_comparisons
    {Z : Type*} [Fintype Z]
    (lambda kappa : MetrizedFractionalLine K)
    (v : Z → HeightOneSpectrum (𝓞 K)) (mult : Z → ℕ)
    (m n : ℕ) (hcop : m.Coprime n)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : spanSingleton (𝓞 K)⁰ a * (lambda.lattice ^ 12) ^ m =
      (kappa.lattice * (nodeBoundaryLine v mult).lattice) ^ m)
    (hn : spanSingleton (𝓞 K)⁰ b * (lambda.lattice ^ 12) ^ n =
      (kappa.lattice * (nodeBoundaryLine v mult).lattice) ^ n) :
    12 * lambda.degree = kappa.degree +
      (∑ z : Z, (mult z : ℝ) *
        Real.log (Nat.card (𝓞 K ⧸ (v z).asIdeal))) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        infiniteDefect (lambda.tensorPower 12)
          (kappa.tensor (nodeBoundaryLine v mult))
          (coprimeScalar m n a b) w := by
  have hOrder := node_orders_of_coprime_powered_comparisons
    lambda kappa v mult m n hcop a b ha hb hm hn
  have h := noether_degree_of_node_section_orders
    lambda kappa v mult (coprimeMumfordSection m n a b)
    (coprimeMumfordSection_ne_zero m n a b ha hb) hOrder
  simpa only [coprimeMumfordSection, inv_inv] using h

section ActualCotangentNodePackets

variable {Z : Type*} [Fintype Z]
  (v : Z → HeightOneSpectrum (𝓞 K))
  [∀ z, ((v z).asIdeal).IsMaximal]
  (S : Z → Type) [∀ z, CommRing (S z)] [∀ z, Algebra (𝓞 K) (S z)]
  (t : ∀ z, S z)
  (ht : ∀ z, ∀ x : S z, t z * x = 0 → x = 0)
  (e : Z → ℕ)
  [∀ z, Module (𝓞 K ⧸ (v z).asIdeal) (S z ⧸ Ideal.span {t z})]
  [∀ z, IsScalarTower (𝓞 K) (𝓞 K ⧸ (v z).asIdeal)
    (S z ⧸ Ideal.span {t z})]
  [∀ z, Module.Finite (𝓞 K ⧸ (v z).asIdeal)
    (S z ⧸ Ideal.span {t z})]

/-- Actual nodal cotangent-cokernel multiplicities, not a freely
chosen discriminant divisor. -/
noncomputable def cotangent_node_integral_mumford_of_coprime_powers
    (lambda kappa : MetrizedFractionalLine K)
    (m n : ℕ) (hcop : m.Coprime n)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : spanSingleton (𝓞 K)⁰ a * (lambda.lattice ^ 12) ^ m =
      (kappa.lattice *
        (nodeBoundaryLine v (cotangentNodeMultiplicity v S t e)).lattice) ^ m)
    (hn : spanSingleton (𝓞 K)⁰ b * (lambda.lattice ^ 12) ^ n =
      (kappa.lattice *
        (nodeBoundaryLine v (cotangentNodeMultiplicity v S t e)).lattice) ^ n)
    (hTensor : Module.finrank K (K ⊗[K] Module.Dual K K) = 1) :
    correctedMumfordLine
      (uncorrectedMumfordIdeal lambda kappa *
        spanSingleton (𝓞 K)⁰
          ((coprimeMumfordSection m n a b)⁻¹))
      (coprimeMumfordSection m n a b)
      (nodeDiscriminantDivisor v (cotangentNodeMultiplicity v S t e))
        ≃ₗ[𝓞 K] (𝓞 K) :=
  node_integral_mumford_of_coprime_powered_comparisons
    lambda kappa v (cotangentNodeMultiplicity v S t e)
    m n hcop a b ha hb hm hn hTensor

/-- The degree result for the same original cotangent-cokernel packets.
The original geometric boundaryCorrection is used, and the analytic
infiniteDefect is retained. -/
theorem noether_degree_of_coprime_cotangent_node_powers
    (lambda kappa : MetrizedFractionalLine K)
    (m n : ℕ) (hcop : m.Coprime n)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : spanSingleton (𝓞 K)⁰ a * (lambda.lattice ^ 12) ^ m =
      (kappa.lattice *
        (nodeBoundaryLine v (cotangentNodeMultiplicity v S t e)).lattice) ^ m)
    (hn : spanSingleton (𝓞 K)⁰ b * (lambda.lattice ^ 12) ^ n =
      (kappa.lattice *
        (nodeBoundaryLine v (cotangentNodeMultiplicity v S t e)).lattice) ^ n) :
    12 * lambda.degree = kappa.degree +
      (∑ z : Z, (cotangentNodeMultiplicity v S t e z : ℝ) *
        Real.log (Nat.card (𝓞 K ⧸ (v z).asIdeal))) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        infiniteDefect (lambda.tensorPower 12)
          (kappa.tensor (boundaryCorrection
            (fun z => (v z).asIdeal) (fun z => (v z).ne_bot) S t e))
          (coprimeScalar m n a b) w := by
  have h := noether_degree_of_coprime_powered_node_comparisons
    lambda kappa v (cotangentNodeMultiplicity v S t e)
    m n hcop a b ha hb hm hn
  rw [← cotangentBoundary_eq_nodeBoundary v S t ht e] at h
  exact h

end ActualCotangentNodePackets

end ArithCoh.DRR.Noether
