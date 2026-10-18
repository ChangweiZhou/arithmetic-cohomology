module

public import RequestProject.Jorgenson.ForwardSpinCoverSpectralControl
public import RequestProject.Jorgenson.ForwardSpinEllipticZetaDirichlet
public import RequestProject.Jorgenson.ForwardFlatTorusZeroMode
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Original index-two covering spectral zeta equals scalar plus spin zeta

Unlike a conditional "cover-splitting" theorem, this producer
starts from the ACTUAL infinite Fourier heat sums of:
  (1) the original elliptic scalar Laplacian,
  (2) a genuine epsilon/delta half-character flat spin line,
  (3) one of the three original index-two geometric covering tori.

The complete heat sum was proved by a global Fourier parity/shear
bijection and absolute Gaussian summability:
  H_cover = H_scalar + H_spin.

Each has an independently constructed two-term heat expansion,
and zero multiplicities are respectively 1, 1 and 0. For t>0
the ACTUAL cutoff-subtracted heat remainder therefore satisfies:
  R_cover(t)=R_scalar(t)+R_spin(t).
Thus the holomorphic Mellin remainders also add for Re(s)>-1.

We construct the corresponding scalar and cover zetas from
their OWN literal original heat remainder and zero-mode
normalization, instead of defining them to be the sum/difference
of the target zeta functions. For Re(s)>-1,

  Z_cover(s) = Z_scalar(s) + Z_spin(s).

The scalar and cover each have Z(0)=-1, while nontrivial spin
has Z(0)=0. The derivative and determinant ratio are extracted
from this genuine analytic equality in the next module.

No Lean/Lake compilation, CI or new branch.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Filter
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

/-- Exactly one harmonic scalar mode survives on the ordinary
elliptic torus, including arbitrary nonsquare period tau=a+i*b. -/
theorem originalUntwistedZeroIndex_card_one
    (a b : ℝ) (hb : 0 < b) :
    Nat.card (ZeroIndex (spinHalfIndexEigenvalue a b false false)) = 1 := by
  have hz := flatTorusFrequency_zero_card a b hb.ne'
  simpa only [spinHalfIndexEigenvalue, spinHalfEigenvalue,
    spinHalfFrequencyX, spinHalfFrequencyY, halfTwist,
    add_zero] using hz

/-- The genuine covering zeta's regular part is built from its
ACTUAL index-two covering heat function and zero-mode-subtracted
Mellin remainder. -/
def originalCoverMellinRemainder (c : SpinDoubleCoverKind)
    (a b : ℝ) (hb : 0 < b) (s : ℂ) : ℂ :=
  mellin (twoTermHeatRemainder
    (spinDoubleCoverIndexEigenvalue c a b)
    (spinDoubleCoverTwoTermExpansion c a b hb) 1) s

/-- The scalar regularized zeta is constructed separately from the
actual untwisted half-characteristic zero-mode-containing heat
trace. Its small-time subtraction includes the unique scalar zero
mode, and consequently it has Z(0)=-1, not zero. -/
def originalEllipticScalarZeta (a b : ℝ) (hb : 0 < b)
    (s : ℂ) : ℂ :=
  (s*(originalSpinMellinRemainder a b hb false false s +
      (((b/(4*Real.pi) : ℝ) : ℂ))/(s-1))-1)/
    Complex.Gamma (s+1)

/-- The COVERING torus is a genuine scalar surface with twice
the area but still exactly one harmonic zero mode. -/
def originalEllipticCoverZeta (c : SpinDoubleCoverKind)
    (a b : ℝ) (hb : 0 < b) (s : ℂ) : ℂ :=
  (s*(originalCoverMellinRemainder c a b hb s +
      (((2*b/(4*Real.pi) : ℝ) : ℂ))/(s-1))-1)/
    Complex.Gamma (s+1)

theorem originalEllipticScalarZeta_zero
    (a b : ℝ) (hb : 0 < b) :
    originalEllipticScalarZeta a b hb 0 = -1 := by
  simp [originalEllipticScalarZeta,Complex.Gamma_one]

theorem originalEllipticCoverZeta_zero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalEllipticCoverZeta c a b hb 0 = -1 := by
  simp [originalEllipticCoverZeta,Complex.Gamma_one]

/-- The SAME actual heat-remainder function on the covering torus
is the sum of its base scalar and nontrivial spin remainders for
every POSITIVE time. This uses the true zero-mode multiplicities
and the true covering heat identity; it does not postulate Mellin
linearity or a spectral determinant value. -/
theorem originalCoverHeatRemainder_eq_scalar_add_spin
    (c : SpinDoubleCoverKind) (a b t : ℝ)
    (hb : 0 < b) (ht : 0 < t) :
    twoTermHeatRemainder
      (spinDoubleCoverIndexEigenvalue c a b)
      (spinDoubleCoverTwoTermExpansion c a b hb) 1 t =
    twoTermHeatRemainder
      (spinHalfIndexEigenvalue a b false false)
      (originalSpinTwoTermExpansion a b hb false false) 1 t +
    twoTermHeatRemainder
      (spinHalfIndexEigenvalue a b (spinCoverEpsilon c)
        (spinCoverDelta c))
      (originalSpinTwoTermExpansion a b hb
        (spinCoverEpsilon c) (spinCoverDelta c)) 1 t := by
  have hc := spinDoubleCoverHeat_eq_scalar_add_spin c a b t hb.ne' ht
  have hzC := spinDoubleCoverZeroIndex_card_one c a b hb.ne'
  have hzS := originalUntwistedZeroIndex_card_one a b hb
  have hzT := originalSpinZeroIndex_card_zero a b hb
    (spinCoverEpsilon c) (spinCoverDelta c)
    (spinCoverCharacter_nontrivial c)
  unfold twoTermHeatRemainder positiveHeatFunction
  rw [hzC,hzS,hzT]
  change
    ((((spinDoubleCoverHeat c a b t - 1 : ℝ) : ℂ) -
      (Ioc (0 : ℝ) 1).indicator
        (fun u : ℝ => (((2*(b/(4*Real.pi)))/u-1 : ℝ) : ℂ)) t)) =
    (((spinHalfFourierHeat a b false false t-1 : ℝ) : ℂ) -
      (Ioc (0 : ℝ) 1).indicator
        (fun u : ℝ => (((b/(4*Real.pi))/u-1 : ℝ) : ℂ)) t) +
    (((spinHalfFourierHeat a b (spinCoverEpsilon c)
      (spinCoverDelta c) t : ℝ) : ℂ) -
      (Ioc (0 : ℝ) 1).indicator
        (fun u : ℝ => (((b/(4*Real.pi))/u : ℝ) : ℂ)) t)
  by_cases hcut : t ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem hcut]
    rw [hc]
    push_cast
    ring
  · simp only [indicator_of_notMem hcut]
    rw [hc]
    push_cast
    ring

/-- The same previously constructed spectral-control estimates
imply that EACH genuine original Mellin remainder is convergent
on the complete open half-plane Re(s)>-1. -/
theorem originalCoverMellinRemainder_differentiableAt
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (originalCoverMellinRemainder c a b hb) s := by
  exact (spinDoubleCoverSpectralControl c a b hb).
    twoTermHeatRemainder_mellin_differentiableAt
      (spinDoubleCoverTwoTermExpansion c a b hb)
      (a := (1 : ℝ)) (by norm_num) (by norm_num)
      (s := s) (by simpa using hs)

/-- Analytic identity for the independently constructed genuine
Mellin remainders. All three integrals converge and the equality
follows by true Lebesgue/Mellin linearity on their original heat
functions. -/
theorem originalCoverMellinRemainder_eq_scalar_add_spin
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : -1 < s.re) :
    originalCoverMellinRemainder c a b hb s =
      originalSpinMellinRemainder a b hb false false s +
      originalSpinMellinRemainder a b hb
        (spinCoverEpsilon c) (spinCoverDelta c) s := by
  let ES := originalSpinTwoTermExpansion a b hb false false
  let ET := originalSpinTwoTermExpansion a b hb
      (spinCoverEpsilon c) (spinCoverDelta c)
  have hScalar := (originalSpinSpectralControl a b hb false false).
    twoTermHeatRemainder_mellinConvergent ES
      (a := (1 : ℝ)) (by norm_num) (by norm_num)
      (s := s) (by simpa only [ES] using hs)
  have hSpin := (originalSpinSpectralControl a b hb
      (spinCoverEpsilon c) (spinCoverDelta c)).
    twoTermHeatRemainder_mellinConvergent ET
      (a := (1 : ℝ)) (by norm_num) (by norm_num)
      (s := s) (by simpa only [ET] using hs)
  have hAdd := (hasMellin_add hScalar hSpin).2
  have hFunc : mellin (twoTermHeatRemainder
      (spinDoubleCoverIndexEigenvalue c a b)
      (spinDoubleCoverTwoTermExpansion c a b hb) 1) s =
      mellin (fun t : ℝ =>
        twoTermHeatRemainder
          (spinHalfIndexEigenvalue a b false false) ES 1 t +
        twoTermHeatRemainder
          (spinHalfIndexEigenvalue a b
            (spinCoverEpsilon c) (spinCoverDelta c)) ET 1 t) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    rw [originalCoverHeatRemainder_eq_scalar_add_spin
      c a b t hb ht]
  unfold originalCoverMellinRemainder originalSpinMellinRemainder
  rw [hFunc]
  exact hAdd

/-- MAIN ORIGINAL ANALYTIC COVER DIRECT SUM:
the actual index-two covering zeta is the genuine base scalar zeta
plus the genuine nontrivial spin zeta near zero. No zeta equality
has been supplied as an input or used to define any of the
three functions. -/
theorem originalCoverZeta_eq_scalar_add_spin
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : -1 < s.re) :
    originalEllipticCoverZeta c a b hb s =
      originalEllipticScalarZeta a b hb s +
      originalSpinZeta a b hb
        (spinCoverEpsilon c) (spinCoverDelta c)
        (spinCoverCharacter_nontrivial c) s := by
  rw [originalEllipticCoverZeta,originalEllipticScalarZeta,
      originalSpinZeta,
      originalCoverMellinRemainder_eq_scalar_add_spin
        c a b hb hs]
  push_cast
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
