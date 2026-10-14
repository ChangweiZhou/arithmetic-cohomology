module

public import RequestProject.Jorgenson.ForwardOriginalEllipticPoleClearedAnalyticCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticRawAuxiliaryScalingCore
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! The original pole-cleared identity theorem, from complex agreement near s=2 on Re(s)>1, and cancellation of s-1 on a genuine complex neighborhood of zero. Historical area-one names denote auxiliary analytic normalization, not a geometric metric construction or eta value. -/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

/-- Pole-cleared equality over the entire *complex open set*
Re(s)>1, proved by the genuinely original positive Fourier
spectrum rather than an assumed analytic continuation. -/
theorem originalRawPoleCleared_eq_scaledArea_onDirichlet
    (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalRawScalarPoleCleared a b hb s =
      (b : ℂ)^s * originalAreaOnePoleCleared a b hb s := by
  have hs1 : s ≠ 1 := by
    intro he
    rw [he] at hs
    norm_num at hs
  rw [originalRawScalarPoleCleared_eq a b hb s hs1,
    originalAreaOnePoleCleared_eq a b hb s hs1,
    originalScalarZeta_eq_areaOneZeta_onDirichlet a b hb hs]
  ring

/-- Identity theorem on the OPEN CONVEX half-plane Re(s)>-1.
The equality set includes an open neighborhood of s=2 (Re>1),
so the genuine pole-cleared holomorphic functions coincide on
the entire domain, particularly at and near zero.

No equality between raw and area zetas at s=0 has been assumed. -/
theorem originalRawPoleCleared_eq_scaledArea
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : -1 < s.re) :
    originalRawScalarPoleCleared a b hb s =
      (b : ℂ)^s * originalAreaOnePoleCleared a b hb s := by
  let U := originalEllipticPoleClearDomain
  have ho : IsOpen U := originalEllipticPoleClearDomain_isOpen
  have hc : IsPreconnected U :=
    originalEllipticPoleClearDomain_isPreconnected
  have hraw : AnalyticOnNhd ℂ (originalRawScalarPoleCleared a b hb) U :=
    (analyticOnNhd_iff_differentiableOn ho).mpr
      (originalRawScalarPoleCleared_differentiableOn a b hb)
  have harea : AnalyticOnNhd ℂ
      (fun z : ℂ => (b : ℂ)^z *
        originalAreaOnePoleCleared a b hb z) U :=
    (analyticOnNhd_iff_differentiableOn ho).mpr
      (originalScaledAreaPoleCleared_differentiableOn a b hb)
  have hpoint : (2 : ℂ) ∈ U := by
    norm_num [U,originalEllipticPoleClearDomain]
  have hnear :
      (originalRawScalarPoleCleared a b hb) =ᶠ[𝓝 (2:ℂ)]
      (fun z : ℂ => (b : ℂ)^z *
        originalAreaOnePoleCleared a b hb z) := by
    have hOpen : IsOpen {z : ℂ | 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hm : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hOpen.mem_nhds hm] with z hz
    exact originalRawPoleCleared_eq_scaledArea_onDirichlet
      a b hb hz
  exact (hraw.eqOn_of_preconnected_of_eventuallyEq
    harea hc hpoint hnear) hs

/-- On a genuine complex neighborhood of s=0, cancelling
s-1 identifies the ORIGINAL raw heat zeta with the
area-one theta zeta after metric scaling b^s. -/
theorem originalScalarZeta_eventuallyEq_scaledAreaAtZero
    (a b : ℝ) (hb : 0 < b) :
    (originalEllipticScalarZeta a b hb) =ᶠ[𝓝 (0:ℂ)]
      (fun s : ℂ => (b : ℂ)^s *
        originalAreaOneRegularizedZeta a b hb s) := by
  have hOpen : IsOpen {s : ℂ | -1 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_ne_fun continuous_id continuous_const)
  have h0 : (0 : ℂ) ∈ {s : ℂ | -1 < s.re ∧ s ≠ 1} := by
    norm_num
  filter_upwards [hOpen.mem_nhds h0] with s hs
  have hEq := originalRawPoleCleared_eq_scaledArea a b hb hs.1
  rw [originalRawScalarPoleCleared_eq a b hb s hs.2,
    originalAreaOnePoleCleared_eq a b hb s hs.2] at hEq
  have hne : s-1 ≠ 0 := sub_ne_zero.mpr hs.2
  exact mul_left_cancel₀ hne (by
    calc
      (s-1)*originalEllipticScalarZeta a b hb s =
        (b:ℂ)^s*((s-1)*originalAreaOneRegularizedZeta a b hb s) :=
          hEq
      _ = (s-1)*((b:ℂ)^s*originalAreaOneRegularizedZeta a b hb s) := by ring)

end ArithCoh.Jorgenson.ForwardElliptic
end
