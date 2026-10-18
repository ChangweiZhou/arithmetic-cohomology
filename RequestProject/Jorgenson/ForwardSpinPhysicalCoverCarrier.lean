module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalQuotient

/-! Exact original quotient carrier aliases, separated from associated-line geometry. -/

@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Original physical complex-period 2:1 covering quotient. -/
abbrev OriginalSpinPhysicalCover (c : SpinDoubleCoverKind)
    (a b : ℝ) (hb : 0 < b) :=
  ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb

/-- Actual ORIGINAL base complex-period torus. -/
abbrev OriginalSpinGeometricBase (a b : ℝ) (hb : 0 < b) :=
  ℂ ⧸ flatComplexPeriodLattice a b hb.ne'

end ArithCoh.Jorgenson.ForwardFlatTorus
