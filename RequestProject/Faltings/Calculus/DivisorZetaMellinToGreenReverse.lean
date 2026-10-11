import RequestProject.Faltings.Calculus.DivisorZetaMellinRescaledPole
import RequestProject.Faltings.Calculus.DivisorZetaResidueFromSummableGreenError

/-!
# Faltings 1984, p.421 (Z07): reverse-composed theta/Mellin → GREEN residue

Three independent existing conditional producers are now COMPOSED:
  (1) the original normalised Gaussian theta/Mellin expansion gives
      a positive Epstein pole with exact coefficient
           rho = 2*pi^(N/2)/(covol*Gamma(N/2));
  (2) change of variables p=s*r*[K:Q] gives the exact 1/(r*[K:Q])
      factor at sigma=N/(r*[K:Q]);
  (3) a classwise, nonnegative SUMMABLE orbit error bounds the
      Green-series discrepancy from the NORMALIZED Epstein model.

This new endpoint does NOT assume the Green series pole, positive
Green residue, Hodge negativity, or a whole-series error estimate.
All numerical coefficients and the positive conclusion are OUTPUTS.

The still-open predecessors are geometric/analytic, not renamed
forms of the desired conclusion:
  * the honest lattice theta/Mellin identity and normal tails,
  * identification of the ORIGINAL K-unit-orbit Epstein SERIES
    with the Mellin lattice series after the parameter change,
  * individual-orbit Green/Epstein error dominated uniformly near
    the pole by ONE SUMMABLE orbit majorant.
A one-sided Green <= Epstein estimate does NOT imply the latter.
This is deliberately a conditional fixed-class theorem, not a
claim of meromorphic continuation of the original Faltings zeta.

No Actions or root import; focused pinned Lean check still required.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology BigOperators

namespace ArithCoh.Faltings.Calculus

/-- A conditional RIGHT-HAND positive residue for the ORIGINAL
Green-weighted fixed-class orbit Dirichlet series.

Geometric data:
  N = REAL rank of the section lattice,
  k = [K:Q], r = generic deg L,
  covol = positive theta covolume,
  c = positive factor for torsion-unit, metric, and selected
      representative normalizations.

The Mellin identity and summable termwise error are explicit
earlier analytic obligations. No hypothesis assumes the
Green residue or its positivity. -/
theorem fixedClass_green_positive_residue_from_theta_Mellin
    {Orbit : Type*}
    (N covol r k unitFactor deltaM deltaOrbit : ℝ)
    (Z regularTail : ℝ → ℝ)
    (R : ℝ)
    (green epstein : ℝ → Orbit → ℝ)
    (majorant : Orbit → ℝ)
    (hN : 0 < N) (hcovol : 0 < covol)
    (hr : 0 < r) (hk : 0 < k)
    (hUnit : 0 < unitFactor)
    (hdeltaM : 0 < deltaM) (hdeltaOrbit : 0 < deltaOrbit)
    (hMellin : ∀ p, N < p → p < N+deltaM →
      Z p = epsteinMellinFactor p *
        (2/(covol*(p-N)) + regularTail p))
    (hTail : Tendsto regularTail (𝓝[>] N) (𝓝 R))
    (hFactor : Tendsto epsteinMellinFactor
      (𝓝[>] N) (𝓝 (epsteinMellinFactor N)))
    (hEpsteinOrbitIdentification : ∀ s,
      N/(r*k) < s → s < N/(r*k)+deltaOrbit →
      (∑' q : Orbit, epstein s q) = Z ((r*k)*s))
    (hMajorantSummable : Summable majorant)
    (hMajorantNonneg : ∀ q, 0 ≤ majorant q)
    (hSeriesSummable : ∀ s,
      N/(r*k) < s → s < N/(r*k)+deltaOrbit →
      Summable (green s) ∧ Summable (epstein s))
    (hGreenEpsteinError : ∀ s,
      N/(r*k) < s → s < N/(r*k)+deltaOrbit →
      ∀ q : Orbit,
      |green s q - unitFactor*epstein s q| ≤ majorant q) :
    Tendsto
      (fun s : ℝ => (s-N/(r*k)) *
        (∑' q : Orbit, green s q))
      (𝓝[>] (N/(r*k)))
      (𝓝 (unitFactor *
          ((2*epsteinMellinFactor N/covol)/(r*k)))) ∧
    0 < unitFactor *
          ((2*epsteinMellinFactor N/covol)/(r*k)) := by
  have hEpsteinSource :=
    epstein_positive_pole_of_theta_Mellin_expansion
      N covol deltaM Z regularTail R
      hN hcovol hdeltaM hMellin hTail hFactor
  have hRescaled :=
    epstein_pole_rescaled_to_arithmetic_parameter
      N r k (2*epsteinMellinFactor N/covol)
      hr hk hEpsteinSource.2 Z hEpsteinSource.1
  have hEpsteinOrbitPole :
      Tendsto (fun s : ℝ =>
        (s-N/(r*k)) * (∑' q : Orbit, epstein s q))
        (𝓝[>] (N/(r*k)))
        (𝓝 ((2*epsteinMellinFactor N/covol)/(r*k))) := by
    have hEquality :
        (fun s : ℝ =>
          (s-N/(r*k)) * (∑' q : Orbit, epstein s q)) =ᶠ[𝓝[>] (N/(r*k))]
        (fun s : ℝ =>
          (s-N/(r*k))* Z ((r*k)*s)) := by
      filter_upwards
        [Ioo_mem_nhdsGT
          (by linarith : N/(r*k) < N/(r*k)+deltaOrbit)]
        with s hs
      rw [hEpsteinOrbitIdentification s hs.1 hs.2]
    exact hRescaled.1.congr' hEquality.symm
  exact fixedClass_green_residue_of_scaled_Epstein_error
    green epstein majorant
    (N/(r*k)) ((2*epsteinMellinFactor N/covol)/(r*k))
    unitFactor deltaOrbit
    hRescaled.2 hUnit hdeltaOrbit
    hMajorantSummable hMajorantNonneg
    hSeriesSummable hGreenEpsteinError hEpsteinOrbitPole

/-- Under N=n*[K:Q], the theta/Mellin pole is at Faltings's
actual p.421 critical abscissa n/r, NOT at N/r.
The field-degree cancellation is derived from the earlier
rescaling lemma rather than inserted into a new axiom. -/
theorem fixedClass_green_positive_residue_at_source_abscissa
    {Orbit : Type*}
    (n covol r k unitFactor deltaM deltaOrbit : ℝ)
    (Z regularTail : ℝ → ℝ) (R : ℝ)
    (green epstein : ℝ → Orbit → ℝ)
    (majorant : Orbit → ℝ)
    (hn : 0 < n) (hcovol : 0 < covol)
    (hr : 0 < r) (hk : 0 < k)
    (hUnit : 0 < unitFactor)
    (hdeltaM : 0 < deltaM) (hdeltaOrbit : 0 < deltaOrbit)
    (hMellin : ∀ p, n*k < p → p < n*k+deltaM →
      Z p = epsteinMellinFactor p *
        (2/(covol*(p-n*k)) + regularTail p))
    (hTail : Tendsto regularTail (𝓝[>] (n*k)) (𝓝 R))
    (hFactor : Tendsto epsteinMellinFactor
      (𝓝[>] (n*k)) (𝓝 (epsteinMellinFactor (n*k))))
    (hEpsteinOrbitIdentification : ∀ s,
      n/r < s → s < n/r+deltaOrbit →
      (∑' q : Orbit, epstein s q) = Z ((r*k)*s))
    (hMajorantSummable : Summable majorant)
    (hMajorantNonneg : ∀ q, 0 ≤ majorant q)
    (hSeriesSummable : ∀ s,
      n/r < s → s < n/r+deltaOrbit →
      Summable (green s) ∧ Summable (epstein s))
    (hGreenEpsteinError : ∀ s,
      n/r < s → s < n/r+deltaOrbit →
      ∀ q : Orbit,
      |green s q - unitFactor*epstein s q| ≤ majorant q) :
    Tendsto (fun s : ℝ =>
      (s-n/r)*(∑' q : Orbit, green s q))
      (𝓝[>] (n/r))
      (𝓝 (unitFactor *
        ((2*epsteinMellinFactor (n*k)/covol)/(r*k)))) ∧
    0 < unitFactor *
      ((2*epsteinMellinFactor (n*k)/covol)/(r*k)) := by
  have hnk : 0 < n*k := mul_pos hn hk
  have hSigma : (n*k)/(r*k) = n/r :=
    arithmetic_class_critical_abscissa n r k hr hk
  have h := fixedClass_green_positive_residue_from_theta_Mellin
    (n*k) covol r k unitFactor deltaM deltaOrbit
    Z regularTail R green epstein majorant
    hnk hcovol hr hk hUnit hdeltaM hdeltaOrbit
    hMellin hTail hFactor
    (by
      intro s hs hsδ
      rw [hSigma] at hs hsδ
      exact hEpsteinOrbitIdentification s hs hsδ)
    hMajorantSummable hMajorantNonneg
    (by
      intro s hs hsδ
      rw [hSigma] at hs hsδ
      exact hSeriesSummable s hs hsδ)
    (by
      intro s hs hsδ q
      rw [hSigma] at hs hsδ
      exact hGreenEpsteinError s hs hsδ q)
  simpa only [hSigma] using h

end ArithCoh.Faltings.Calculus
