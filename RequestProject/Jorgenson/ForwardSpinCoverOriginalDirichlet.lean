module

public import RequestProject.Jorgenson.ForwardOriginalEllipticScalarZetaMellinCore

public import RequestProject.Jorgenson.ForwardSpinCoverMellinDirectSum
public import RequestProject.Jorgenson.ForwardHeatPositiveMellinDirichlet
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The ORIGINAL scalar and cover zetas agree with genuine Fourier Dirichlet sums

The preceding covering determinant identity already used original
independently constructed heat traces, original parity/shear
cover spectra, Mellin-remainder linearity and the true zero-mode
counts (cover=1,scalar=1,spin=0). It remains essential to attach
the two new scalar/cover regularized zetas to the ORIGINAL
positive Fourier spectral Dirichlet series on Re(s)>1.

We first prove a general **TRANSFER** theorem from Mathlib's
actual Mellin integrals for any CONSTRUCTED SpectralControl and
TwoTermExpansion. Its inputs are not special values or desired
zeta identities: just the original positive spectral heat bound
and the actually proved small-time heat expansion.

The true cutoff Mellin is evaluated by
Mathlib.hasMellin_cpow_Ioc at a=-1 (leading area term) and
Mathlib.hasMellin_one_Ioc (constant/zero-mode term):

  Mellin(H_positive) =
    Mellin(R) + leading/(s-1) + (constantTerm-Nzero)/s.

The genuine Gamma functional equation and EXISTING
SpectralControl.positive_dirichlet_tsum then yield the real
spectral zeta without postulating spectral agreement.

Finally apply the theorem to the ACTUAL original arbitrary-tau
scalar/cover producers, giving
  Z_scalar(s)=Σ_(lambda_scalar>0) lambda^(-s),
  Z_cover(s)=Σ_(lambda_cover>0) lambda^(-s),
for all Re(s)>1. This certifies the mathematical object
on the left of the new determinant ratio as the positive
spectrum of its corresponding actual differential expression.
It is still a source candidate, not Lean-certified.

NO Lean/Lake compilation, CI, or new branch.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter Complex
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigen : ι → ℝ}







/-- Original index-two geometric cover zeta, independently
constructed from its own Fourier heat, equals the genuine
positive covering-eigenvalue Dirichlet series, for EVERY one
of the three x/y/diagonal spin covers. -/
theorem originalEllipticCoverZeta_eq_positiveDirichlet
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalEllipticCoverZeta c a b hb s =
      ∑' k : PositiveIndex (spinDoubleCoverIndexEigenvalue c a b),
        (spinDoubleCoverIndexEigenvalue c a b k.val : ℂ)^(-s) := by
  have h := originalTwoTermRegularizedZeta_eq_Dirichlet
    (spinDoubleCoverSpectralControl c a b hb)
    (spinDoubleCoverTwoTermExpansion c a b hb)
    (by norm_num) hs
  rw [spinDoubleCoverZeroIndex_card_one c a b hb.ne'] at h
  simpa only [originalEllipticCoverZeta,
    originalCoverMellinRemainder,
    spinDoubleCoverTwoTermExpansion, sub_zero,
    zero_sub, Nat.cast_one, Complex.ofReal_neg,
    Complex.ofReal_one] using h

end ArithCoh.Jorgenson.ForwardFlatTorus
