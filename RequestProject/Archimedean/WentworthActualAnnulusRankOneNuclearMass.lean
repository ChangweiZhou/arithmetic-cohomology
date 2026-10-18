module

public import RequestProject.Archimedean.WentworthAnnulusRankOneMassCore

public import RequestProject.Archimedean.WentworthForwardSignedHaarAnnulusDiagonal
public import RequestProject.Archimedean.WentworthGeometricTransferRankOneAdjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# Literal rank-ONE nuclear mass for the physical two-sided annulus diagonal

Previously A_epsilon was a norm-summable series of rank-TWO signed
Haar blocks. This is enough for boundedness but a trace-nuclear
witness should count the two individual signed rank-one operators,
NOT only the operator norm of their SUM.

We split each of the ACTUAL positive and negative signed Haar
blocks into its one-dimensional Hilbert rank-one projection,
calculate their separate exact operator norms, and prove

 sum_n (||A_n,+|| + ||A_n,-||)
     <= 4 epsilon² / (1-epsilon)³.

The total rank-one operator sum equals the previously constructed
full physical annulus diagonal A_epsilon, and the zero-frequency
mode is still omitted. Unlike a Schatten-1 API, this is an
explicit concrete absolutely summable decomposition and nuclear
mass estimate, not a claimed Fredholm determinant theorem.

All objects act on the SAME original complex probability-Haar
L² circle, with both Fourier orientations present.

SOURCE ONLY; no Lean/lake compilation, CI, or axiom audit.
-/

/-! Compatibility facade preserving all original public imports and names.
The original body is provided by the narrow core.
This broad facade is UNCOMPILED by the focused core check. -/
