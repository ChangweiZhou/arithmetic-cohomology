module

public import RequestProject.Mumford.OriginalS6ChartTensorSheafRefinement
public import RequestProject.Mumford.OriginalFrameSquaredSheafNaturalityCore
public import RequestProject.RelativeCanonical.ChartTensor

/-!
# G1.9 — native chartTensorIso naturality from an ACTUAL presheaf square

The earlier G1.9 outer refinement proof transported a specific
coordinatewise chart product square through the ACTUAL module
sheafification functor. The original same-cover frame gauge
requires the SAME mechanism with a DIFFERENT concrete sheaf
morphism, not with a cover-refinement map.

Here the specific sheafification computation is isolated once
for ANY actual morphisms of chart-module sheaves

  u1 : Chart_U(g1) → Chart_V(h1),
  u2 : Chart_U(g2) → Chart_V(h2),
  u3 : Chart_U(g3) → Chart_V(h3),

under one explicitly stated square involving the PRE-EXISTING
`chartTensorPresheafMap` of the genuine chart multiplication.
The conclusion is an equality of the REAL SHEAFIFIED tensor
comparison `chartTensorIso`, including the native
`sheafifyUnderlyingIso` counit.

The premise is deliberately the original concrete PRESHEAF
multiplication square, NOT the desired sheaf/norm map square.
We will discharge that premise for the original omega frame
gauge in the next module using ACTUAL chart sections, pure
tensor extensionality and the true squared gauge u_i².

This provides a focused reusable sheafification endpoint,
without constructing any new norm or Mumford isomorphism.

UNCOMPILED SOURCE CANDIDATE. No Lean/Lake/CI/axiom audit.
-/

/-! Original declarations re-exported from the narrow core. -/
