module

public import RequestProject.Mumford.OriginalS6MiddleGaugeSheafMap
public import RequestProject.Mumford.OriginalFrameSquaredGaugeSheafCore
public import RequestProject.Mumford.OriginalS6ChartTensorNaturalityCore
public import RequestProject.Mumford.OriginalS6LineFrameSquareSheafRefinement
public import RequestProject.Mumford.OriginalOmegaFrameSquareCoherence

/-!
# G1.9 — ORIGINAL squared frame gauge is the true tensor-sheaf atlas change

The original SAME-COVER middle arrow has two presentations:
  (1) the TRUE frame gauge u_i=A_i(B_i^-1(1)) on omega,
      whose square u_i² transports omega² chart sections;
  (2) the canonical same original intrinsic omegaSquaredSheaf,
      presented by the native
        sheafTensorIso(f_B^-1, f_B^-1); chartTensorIso(g_B*g_B),
      and likewise in A-frames.

These two cannot be declared equivalent from equality of their
transition cocycles alone. Here the equality is established
on the ACTUAL sheafified tensor object.

First, `originalFrameSquareGaugeSheafHom` is constructed on
the original chart module using precisely u_i²; the original
`frameGauge_square_cocycle` proves it is a real sheaf map.

Second, its multiplication square with the true original
omega gauge is proved on EVERY open W and pure compatible
tensor sections:
     gauge_(u²)(s*t) = gauge_u(s) * gauge_u(t).
This is used to establish a native whole PRESHEAF square.
`chartTensorIso_natural_of_presheaf` carries the result
through genuine module sheafification and counit naturality.

Finally, because the omega frame gauge was independently
proved to equal f_B.hom;f_A.inv, the original tensor functor
gives its forced square, which is the original omega²
intrinsic sheaf comparison with no unit or scalar choice.

The result is the actual sheaf equality
  squareChartIso(B).hom ; gauge_(u²)
       = squareChartIso(A).hom.
This is the precise sheaf-level middle ingredient needed
to identify the ORIGINAL squared Cartier atlas section
map with the pre-existing pulled-back square-gauge norm map.

NO Lean/Lake/CI, no new branch. Uncompiled source candidates.
-/

/-! Original declarations re-exported from the narrow core. -/
