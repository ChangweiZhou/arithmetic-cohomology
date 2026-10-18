module

public import RequestProject.Archimedean.WentworthFourierTransferNuclearCore
public import RequestProject.Archimedean.WentworthCircleFourier
public import RequestProject.Archimedean.WentworthSignedHaarNuclearCore
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# Wentworth Proposition 3.5 — literal two-sided Haar Fourier nuclear factor

The existing transfer nuclear core used a SINGLE real positive-frequency
lp² sector. Here BOTH Fourier signs are represented in the ORIGINAL
complex probability-Haar circle Hilbert space H, with the constant mode
omitted exactly. This is a genuine series of operators on H, not a
numerical series subsequently called an operator.

For m=n+1 the real multiplier of EACH sign is
  2*m*eps^m/(1-eps^(2*m)).
The two rank-one projections are constructed from the actual Fourier
Hilbert basis, so their individual operator norms equal 1. Their
combined scalar norm mass is exactly the already established
twoSidedTransferSymbolWeight eps n = 4*m*eps^m/(1-eps^(2*m)).

Consequently the actual operator-valued series converges absolutely
in the Banach norm and has a nuclear rank-one presentation of total
mass at most 4*eps/(1-eps)^3. This is the WHOLE two-sided diagonal
factor V(U^-_eps)^(-1), not yet the geometric product with the
harmonic exterior inverse E_R(eps)^(-1).

No Schatten-1 ideal or geometric jump determinant is asserted.
-/

/-! Compatibility facade: original public imports are retained.
The declaration body is provided by WentworthSignedHaarNuclearCore.
The broad facade is not kernel-checked by the narrow core check. -/
