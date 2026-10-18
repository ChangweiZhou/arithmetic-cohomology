module

public import RequestProject.Mumford.OriginalS6H0IntrinsicAtlasNaturality
public import RequestProject.Mumford.OriginalS6NativeH0SheafIsoNaturalityCore
public import RequestProject.PNCohomology.TwistResolution
public import RequestProject.SheafCohomology.H0Sections
public import RequestProject.DRR.Divisor.NormLineTensor

/-!
# H13: NATIVE H⁰ sheaf-iso transport equals the actual map on sections

The H12 source candidates established that the original Cartier
H0-to-chart maps are natural when constructed as

  quotientH0ToSections ; originalIntrinsicOmegaChartEquiv.

However the ORIGINAL S6 `quotientH0ToChartSections` was
defined differently: it starts with the native
`PNCoh.HR_linearEquiv_of_iso` on derived cohomology and
then applies the native `Divisor.H0LinearEquiv`.

The two constructions have not been identified. This is the
exact gap preventing H12's semilinear comparison from applying
to the actual original S6 determinant bases, and cannot be
replaced by abstract equality of determinant lines.

This module computes the genuine degree-zero cohomology
comparison on each original H0 element. By unfolding the
NATIVE `HR_linearEquiv_of_iso` and `H0Sec` and using the
already proved `SheafCoh.H0AddEquiv_comp_mk₀`,
we obtain the exact commuting square

   HR(phi,L,0) --HR_linearEquiv_of_iso(phi,f,0)--> HR(phi,L',0)
       | H0Sec                                   | H0Sec
       v                                         v
       Gamma(L,top) --f.hom.app(top)--> Gamma(L',top).

There is no chosen cohomology map: the top arrow is exactly
the original `H'mapR` on the real module-sheaf morphism.

The second theorem translates this to the ACTUAL R-linear
`H0LinearEquiv` with its native RestrictScalars wrapper.

Uncompiled Lean SOURCE CANDIDATE. No Lean/Lake/CI or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

/-! The exact native H0/sections comparison squares are re-exported from
`OriginalS6NativeH0SheafIsoNaturalityCore`. -/

end ArithCoh.Mumford.OriginalS6Divisor
