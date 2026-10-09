import RequestProject.Mumford.CoprimeComparison
import RequestProject.DRR.Noether.PoweredComparison

/-!
# The Noether comparison constructed from two coprime powers

The two supplied powered maps determine a nonzero scalar by integer Bézout
powers. Their actual lattice equalities construct the unpowered integral
comparison. The norm of that same scalar is the Bézout combination of the
two powered norm defects. Thus the finite comparison does not suppress an
analytic defect: powered isometries are separate inputs when an unpowered
isometry or numerical Noether equality is asserted.

No powered geometric comparison, Adams--Riemann--Roch producer, global
boundary identification, or Quillen norm normalization is constructed here.
-/

set_option autoImplicit false
noncomputable section
open NumberField ArithCoh.Parshin
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

/-- The coefficients used by the constructed scalar satisfy the real Bézout identity. -/
theorem coprimeScalar_realBezout {m n : ℕ} (hmn : m.Coprime n) :
    (m : ℝ) * (Nat.gcdA m n : ℝ) + (n : ℝ) * (Nat.gcdB m n : ℝ) = 1 := by
  exact_mod_cast Mumford.coprime_bezout hmn

/-- Two actual powered lattice comparisons construct the original integral image lattice. -/
theorem coprimeComparison_lattice (L M : MetrizedFractionalLine K)
    {m n : ℕ} (hmn : m.Coprime n) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hm : FractionalIdeal.spanSingleton (𝓞 K)⁰ c * L.lattice ^ m = M.lattice ^ m)
    (hn : FractionalIdeal.spanSingleton (𝓞 K)⁰ d * L.lattice ^ n = M.lattice ^ n) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (Mumford.coprimeScalar m n c d) *
      L.lattice = M.lattice :=
  Mumford.coprimeScalar_lattice hmn L.lattice_ne_zero M.lattice_ne_zero hc hd hm hn

/-- The integral equivalence is multiplication by the constructed Bézout scalar. -/
def coprimeComparisonEquiv (L M : MetrizedFractionalLine K)
    {m n : ℕ} (hmn : m.Coprime n) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hm : FractionalIdeal.spanSingleton (𝓞 K)⁰ c * L.lattice ^ m = M.lattice ^ m)
    (hn : FractionalIdeal.spanSingleton (𝓞 K)⁰ d * L.lattice ^ n = M.lattice ^ n) :
    (L.lattice : Submodule (𝓞 K) K) ≃ₗ[𝓞 K] (M.lattice : Submodule (𝓞 K) K) :=
  Mumford.coprimeLatticeEquiv hmn L.lattice_ne_zero M.lattice_ne_zero hc hd hm hn

@[simp] theorem coprimeComparisonEquiv_apply (L M : MetrizedFractionalLine K)
    {m n : ℕ} (hmn : m.Coprime n) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hm : FractionalIdeal.spanSingleton (𝓞 K)⁰ c * L.lattice ^ m = M.lattice ^ m)
    (hn : FractionalIdeal.spanSingleton (𝓞 K)⁰ d * L.lattice ^ n = M.lattice ^ n)
    (x : (L.lattice : Submodule (𝓞 K) K)) :
    (coprimeComparisonEquiv L M hmn hc hd hm hn x : K) =
      Mumford.coprimeScalar m n c d * x := rfl

/-- The norm defect of the constructed unpowered map retains both powered norm defects. -/
theorem infiniteDefect_coprimeScalar (L M : MetrizedFractionalLine K)
    {m n : ℕ} (hmn : m.Coprime n) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (w : InfinitePlace K) :
    infiniteDefect L M (Mumford.coprimeScalar m n c d) w =
      (Nat.gcdA m n : ℝ) * poweredInfiniteDefect L M m c w +
        (Nat.gcdB m n : ℝ) * poweredInfiniteDefect L M n d w := by
  have hwc : w c ≠ 0 := (map_ne_zero w).mpr hc
  have hwd : w d ≠ 0 := (map_ne_zero w).mpr hd
  have hlog : Real.log (w (Mumford.coprimeScalar m n c d)) =
      (Nat.gcdA m n : ℝ) * Real.log (w c) +
        (Nat.gcdB m n : ℝ) * Real.log (w d) := by
    rw [Mumford.coprimeScalar, map_mul, map_zpow₀, map_zpow₀,
      Real.log_mul (zpow_ne_zero _ hwc) (zpow_ne_zero _ hwd),
      Real.log_zpow, Real.log_zpow]
  rw [infiniteDefect, hlog, poweredInfiniteDefect_eq, poweredInfiniteDefect_eq]
  have hbez := coprimeScalar_realBezout hmn
  calc
    _ = (Nat.gcdA m n : ℝ) * Real.log (w c) +
        (Nat.gcdB m n : ℝ) * Real.log (w d) +
        ((m : ℝ) * (Nat.gcdA m n : ℝ) + (n : ℝ) * (Nat.gcdB m n : ℝ)) *
          (M.logMetric w - L.logMetric w) := by
      rw [hbez]
      ring
    _ = _ := by ring

/-- Isometries of the two powered maps prove that their constructed unpowered map is an isometry. -/
theorem coprimeComparison_metric (L M : MetrizedFractionalLine K)
    {m n : ℕ} (hmn : m.Coprime n) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hm : ∀ w : InfinitePlace K,
      Real.log (w c) + (m : ℝ) * M.logMetric w = (m : ℝ) * L.logMetric w)
    (hn : ∀ w : InfinitePlace K,
      Real.log (w d) + (n : ℝ) * M.logMetric w = (n : ℝ) * L.logMetric w) :
    ∀ w : InfinitePlace K,
      Real.log (w (Mumford.coprimeScalar m n c d)) + M.logMetric w = L.logMetric w := by
  intro w
  have h := infiniteDefect_coprimeScalar L M hmn hc hd w
  have hm0 : poweredInfiniteDefect L M m c w = 0 := by
    rw [poweredInfiniteDefect_eq]
    have hm' := hm w
    linarith
  have hn0 : poweredInfiniteDefect L M n d w = 0 := by
    rw [poweredInfiniteDefect_eq]
    have hn' := hn w
    linarith
  rw [hm0, hn0, mul_zero, mul_zero, add_zero] at h
  unfold infiniteDefect at h
  linarith

/-- Degree equality is obtained from the constructed unpowered integral isometry. -/
theorem degree_eq_of_coprime_integral_isometries (L M : MetrizedFractionalLine K)
    {m n : ℕ} (hmn : m.Coprime n) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hlattice_m : FractionalIdeal.spanSingleton (𝓞 K)⁰ c * L.lattice ^ m = M.lattice ^ m)
    (hlattice_n : FractionalIdeal.spanSingleton (𝓞 K)⁰ d * L.lattice ^ n = M.lattice ^ n)
    (hmetric_m : ∀ w : InfinitePlace K,
      Real.log (w c) + (m : ℝ) * M.logMetric w = (m : ℝ) * L.logMetric w)
    (hmetric_n : ∀ w : InfinitePlace K,
      Real.log (w d) + (n : ℝ) * M.logMetric w = (n : ℝ) * L.logMetric w) :
    M.degree = L.degree :=
  degree_eq_of_isometry L M (Mumford.coprimeScalar m n c d)
    (Mumford.coprimeScalar_ne_zero m n hc hd)
    (coprimeComparison_lattice L M hmn hc hd hlattice_m hlattice_n)
    (coprimeComparison_metric L M hmn hc hd hmetric_m hmetric_n)

/-- Coprime integral comparisons remove the finite defect and retain the combined analytic defect. -/
theorem noether_degree_of_coprime_integral_comparisons
    (lambda kappa boundary : MetrizedFractionalLine K)
    {m n : ℕ} (hmn : m.Coprime n) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hm : FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
      lambda.lattice ^ (12 * m) = (kappa.lattice * boundary.lattice) ^ m)
    (hn : FractionalIdeal.spanSingleton (𝓞 K)⁰ d *
      lambda.lattice ^ (12 * n) = (kappa.lattice * boundary.lattice) ^ n) :
    12 * lambda.degree = kappa.degree + boundary.degree +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ((Nat.gcdA m n : ℝ) *
          poweredInfiniteDefect (lambda.tensorPower 12) (kappa.tensor boundary) m c w +
        (Nat.gcdB m n : ℝ) *
          poweredInfiniteDefect (lambda.tensorPower 12) (kappa.tensor boundary) n d w) := by
  have hm' : FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
      (lambda.tensorPower 12).lattice ^ m = (kappa.tensor boundary).lattice ^ m := by
    simpa only [PrymCorrelatedPacket.tensorPower_lattice,
      MetrizedFractionalLine.tensor, ← pow_mul] using hm
  have hn' : FractionalIdeal.spanSingleton (𝓞 K)⁰ d *
      (lambda.tensorPower 12).lattice ^ n = (kappa.tensor boundary).lattice ^ n := by
    simpa only [PrymCorrelatedPacket.tensorPower_lattice,
      MetrizedFractionalLine.tensor, ← pow_mul] using hn
  have h := noether_degree_of_integral_comparison lambda kappa boundary
    (Mumford.coprimeScalar m n c d) (Mumford.coprimeScalar_ne_zero m n hc hd)
    (coprimeComparison_lattice _ _ hmn hc hd hm' hn')
  simp_rw [infiniteDefect_coprimeScalar _ _ hmn hc hd] at h
  exact h

/-- Two actual powered integral isometries construct the scalar used by numerical Noether. -/
theorem noether_degree_of_coprime_integral_isometries
    (lambda kappa boundary : MetrizedFractionalLine K)
    {m n : ℕ} (hmn : m.Coprime n) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hlattice_m : FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
      lambda.lattice ^ (12 * m) = (kappa.lattice * boundary.lattice) ^ m)
    (hlattice_n : FractionalIdeal.spanSingleton (𝓞 K)⁰ d *
      lambda.lattice ^ (12 * n) = (kappa.lattice * boundary.lattice) ^ n)
    (hmetric_m : ∀ w : InfinitePlace K,
      Real.log (w c) + (m : ℝ) * (kappa.logMetric w + boundary.logMetric w) =
        (m : ℝ) * (12 * lambda.logMetric w))
    (hmetric_n : ∀ w : InfinitePlace K,
      Real.log (w d) + (n : ℝ) * (kappa.logMetric w + boundary.logMetric w) =
        (n : ℝ) * (12 * lambda.logMetric w)) :
    12 * lambda.degree = kappa.degree + boundary.degree := by
  apply noether_degree_of_integral_isometry lambda kappa boundary
    (Mumford.coprimeScalar m n c d) (Mumford.coprimeScalar_ne_zero m n hc hd)
  · apply coprimeComparison_lattice _ _ hmn hc hd
    · simpa only [PrymCorrelatedPacket.tensorPower_lattice,
        MetrizedFractionalLine.tensor, ← pow_mul] using hlattice_m
    · simpa only [PrymCorrelatedPacket.tensorPower_lattice,
        MetrizedFractionalLine.tensor, ← pow_mul] using hlattice_n
  · apply coprimeComparison_metric _ _ hmn hc hd
    · simpa only [PrymCorrelatedPacket.tensorPower_logMetric,
        MetrizedFractionalLine.tensor, Nat.cast_ofNat] using hmetric_m
    · simpa only [PrymCorrelatedPacket.tensorPower_logMetric,
        MetrizedFractionalLine.tensor, Nat.cast_ofNat] using hmetric_n

end ArithCoh.DRR.Noether
