module

public import RequestProject.Archimedean.WentworthSignedHaarAnnulusDiagonalCore

public import RequestProject.Archimedean.WentworthForwardSignedHaarNuclear
public import RequestProject.Archimedean.WentworthFourierTransferTraceBound
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# The SECOND physical annulus term: genuine two-sided Haar rank-one series

The exact original geometric normal formula proved in
WentworthTruePhysicalSignedTransferCoefficient identifies

 Q_geom = [diagonal annulus A_epsilon] -
          [transfer B_epsilon o actual geometric E_R^{-1}]

mode by mode, with A's scalar coefficient equal to
epsilon^|n| times the ALREADY constructed signed Fourier
rank-one transfer weight B.

This file constructs A_epsilon as an ACTUAL bounded complex-linear
operator on the SAME two-sided complex probability-Haar L²:
  A_epsilon = sum_{m>=1}
      epsilon^m * w_epsilon(m)
       * [rankOne(e_{+m}) + rankOne(e_{-m})].

Unlike the previously constructed composed geometric T_epsilon,
A_epsilon does not involve outer continuation. Its literal
two-orientation rank-one norm mass is O(epsilon²), hence it is
one order smaller than the true composed transfer O(epsilon).

This is an operator construction and absolute norm-summability
proof; equality with the original geometric Q on the full Hilbert
space remains the next coefficientwise assembly. No determinant
or BFK formula is asserted.

SOURCE ONLY, no Lean/lake compilation or recursive axiom audit.
-/

/-! Compatibility facade preserving all original public imports and names.
The original body is provided by the narrow core.
This broad facade is UNCOMPILED by the focused core check. -/
