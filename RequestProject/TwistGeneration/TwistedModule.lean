module

public import RequestProject.TwistGeneration.ChartMapGluing
public import RequestProject.TwistGeneration.TwistedModuleCore

/-!
# Actual twists of a module sheaf by the canonical projective cocycle

The sections are compatible tuples of actual `F`-sections. Sheafness and the
chart comparisons are proved using actual restrictions and actual sheaf gluing.
The projective specialization uses the existing `coordinatePowerCocycle`; it
does not introduce a second projective twisting line sheaf.
-/

/-! Compatibility facade: every declaration (including the two `ModuleChartSec` instances) is
re-exported from `TwistedModuleCore`; the merge of 2026-11-13 removed the byte-identical copies. -/
