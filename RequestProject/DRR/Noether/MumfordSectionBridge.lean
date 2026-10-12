import RequestProject.DRR.Noether.Comparison
import RequestProject.Mumford.GenericLine
import RequestProject.Parshin.PrymCorrelatedPacket.CorrectedLine

/-!
# Mumford generic-section orders to the existing number-field Noether ledger

This uses the actual Mumford.sectionOrd and the proved number-field product formula.
The generic Mumford section c points from kappa to lambda(O)^12; the scalar
expected by Noether.Comparison points in the reverse direction and is c^(-1).
The geometric construction, nodal orders, and metric normalization are open.
-/
set_option autoImplicit false
noncomputable section
open NumberField ArithCoh.Parshin ArithCoh.Mumford
open FractionalIdeal IsDedekindDomain
open scoped nonZeroDivisors BigOperators
namespace ArithCoh.DRR.Noether
variable {K : Type} [Field K] [NumberField K]

private theorem fractionalIdeal_eq_of_counts
    {I J : FractionalIdeal (𝓞 K)⁰ K}
    (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v I = FractionalIdeal.count K v J) : I = J := by
  have hratio : I * J⁻¹ = 1 :=
    fractionalIdeal_eq_one_of_count_eq_zero
      (mul_ne_zero hI (inv_ne_zero hJ)) (by
        intro v
        rw [FractionalIdeal.count_mul K v hI (inv_ne_zero hJ),
          FractionalIdeal.count_inv, h v]
        ring)
  calc
    I = (I * J⁻¹) * J := by rw [mul_assoc, inv_mul_cancel₀ hJ, mul_one]
    _ = 1 * J := by rw [hratio]
    _ = J := one_mul _

private theorem sectionOrd_fractional_frame
    (v : HeightOneSpectrum (𝓞 K)) (J : FractionalIdeal (𝓞 K)⁰ K)
    (c : K) (hc : c ≠ 0) :
    sectionOrd K v (lineSpan (J : Submodule (𝓞 K) K) (1 : K)) c =
      -FractionalIdeal.count K v
        (J * FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹) := by
  have hunit : (c⁻¹ : K) • c = 1 := by
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc
  have hframe :
      lineSpan (J : Submodule (𝓞 K) K) (1 : K) =
        lineSpan ((J * FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹ :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) c := by
    calc
      lineSpan (J : Submodule (𝓞 K) K) (1 : K) =
          lineSpan (J : Submodule (𝓞 K) K) ((c⁻¹ : K) • c) := by rw [hunit]
      _ = lineSpan ((J : Submodule (𝓞 K) K) *
            Submodule.span (𝓞 K) {c⁻¹}) c := lineSpan_smul _ _ _
      _ = lineSpan ((J * FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹ :
            FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) c := by
        simp only [coe_mul, coe_spanSingleton]
  rw [hframe, sectionOrd_lineSpan v _ hc]

def uncorrectedMumfordIdeal
    (lambda kappa : MetrizedFractionalLine K) :
    FractionalIdeal (𝓞 K)⁰ K :=
  lambda.lattice ^ 12 * kappa.lattice⁻¹

/-- CP2 local orders imply the genuine Noether integral image-lattice
equality, for the inverse of the same original generic Mumford section. -/
theorem mumford_lattice_of_section_orders
    (lambda kappa boundary : MetrizedFractionalLine K)
    (delta : HeightOneSpectrum (𝓞 K) →₀ ℤ)
    (c : K) (hc : c ≠ 0)
    (hBoundary : boundary.lattice = divisorIdeal K (-delta))
    (hOrders : ∀ v : HeightOneSpectrum (𝓞 K),
      sectionOrd K v (lineSpan
        ((uncorrectedMumfordIdeal lambda kappa :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K)) c = delta v) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹ * lambda.lattice ^ 12 =
      kappa.lattice * boundary.lattice := by
  let J : FractionalIdeal (𝓞 K)⁰ K := uncorrectedMumfordIdeal lambda kappa
  let u : FractionalIdeal (𝓞 K)⁰ K :=
    FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹
  have hJ : J ≠ 0 :=
    mul_ne_zero (pow_ne_zero 12 lambda.lattice_ne_zero)
      (inv_ne_zero kappa.lattice_ne_zero)
  have hu : u ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hc)
  have hcount : ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v (J * u) = -(delta v) := by
    intro v
    have hs := hOrders v
    change sectionOrd K v (lineSpan (J : Submodule (𝓞 K) K) (1 : K)) c =
      delta v at hs
    rw [sectionOrd_fractional_frame v J c hc] at hs
    change -(FractionalIdeal.count K v (J * u)) = delta v at hs
    linarith
  have hJdelta : J * u = divisorIdeal K (-delta) := by
    apply fractionalIdeal_eq_of_counts (mul_ne_zero hJ hu) (divisorIdeal_ne_zero (-delta))
    intro v
    rw [count_divisorIdeal, Finsupp.neg_apply]
    exact hcount v
  have hmul :
      u * lambda.lattice ^ 12 = (J * u) * kappa.lattice := by
    dsimp [J, uncorrectedMumfordIdeal]
    calc
      u * lambda.lattice ^ 12 =
          (u * lambda.lattice ^ 12) * (kappa.lattice⁻¹ * kappa.lattice) := by
        rw [inv_mul_cancel₀ kappa.lattice_ne_zero, mul_one]
      _ = ((lambda.lattice ^ 12 * kappa.lattice⁻¹) * u) * kappa.lattice := by ring
  calc
    FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹ * lambda.lattice ^ 12 =
        (J * u) * kappa.lattice := hmul
    _ = divisorIdeal K (-delta) * kappa.lattice := by rw [hJdelta]
    _ = kappa.lattice * boundary.lattice := by rw [hBoundary]; ring

/-- The true number-field arithmetic-degree ledger, with the analytic
defect retained rather than assumed to vanish. -/
theorem noether_degree_of_mumford_section_orders
    (lambda kappa boundary : MetrizedFractionalLine K)
    (delta : HeightOneSpectrum (𝓞 K) →₀ ℤ)
    (c : K) (hc : c ≠ 0)
    (hBoundary : boundary.lattice = divisorIdeal K (-delta))
    (hOrders : ∀ v : HeightOneSpectrum (𝓞 K),
      sectionOrd K v (lineSpan
        ((uncorrectedMumfordIdeal lambda kappa :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K)) c = delta v) :
    12 * lambda.degree = kappa.degree + boundary.degree +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        infiniteDefect (lambda.tensorPower 12) (kappa.tensor boundary) c⁻¹ w := by
  apply noether_degree_of_integral_comparison lambda kappa boundary c⁻¹ (inv_ne_zero hc)
  simpa only [PrymCorrelatedPacket.tensorPower_lattice,
    MetrizedFractionalLine.tensor] using
    (mumford_lattice_of_section_orders lambda kappa boundary delta c hc hBoundary hOrders)

/-- Exact arithmetic degree from the original isometric scalar,
not from a freely rescaled one-generator metric. -/
theorem noether_degree_of_mumford_section_isometry
    (lambda kappa boundary : MetrizedFractionalLine K)
    (delta : HeightOneSpectrum (𝓞 K) →₀ ℤ)
    (c : K) (hc : c ≠ 0)
    (hBoundary : boundary.lattice = divisorIdeal K (-delta))
    (hOrders : ∀ v : HeightOneSpectrum (𝓞 K),
      sectionOrd K v (lineSpan
        ((uncorrectedMumfordIdeal lambda kappa :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K)) c = delta v)
    (hMetric : ∀ w : InfinitePlace K,
      Real.log (w (c⁻¹)) + kappa.logMetric w + boundary.logMetric w =
        12 * lambda.logMetric w) :
    12 * lambda.degree = kappa.degree + boundary.degree := by
  apply noether_degree_of_integral_isometry lambda kappa boundary c⁻¹ (inv_ne_zero hc)
  · simpa only [PrymCorrelatedPacket.tensorPower_lattice,
      MetrizedFractionalLine.tensor] using
      (mumford_lattice_of_section_orders lambda kappa boundary delta c hc hBoundary hOrders)
  · intro w
    simpa only [PrymCorrelatedPacket.tensorPower_logMetric,
      MetrizedFractionalLine.tensor, Nat.cast_ofNat, add_assoc] using hMetric w

end ArithCoh.DRR.Noether
