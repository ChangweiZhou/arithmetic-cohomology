module

public import RequestProject.Mumford.OriginalS6NativeH0SheafIsoNaturality
public import RequestProject.Mumford.OriginalS6H0IntrinsicAtlasNaturality
public import RequestProject.Mumford.OriginalS6DivisorSectionCoordinates

/-!
# H13 — the ORIGINAL S6 quotient H⁰-to-chart adapter is the intrinsic section map

The canonical quotient determinant datum of the ORIGINAL
arithmetic S6 curve is built on

  H0(E,N|E) := HR (baseHom(E.ι≫C.f)) (E.ι^*N) 0.

Its original source-to-chart adapter is NOT by definition the
H0-to-intrinsic-sections map: it was produced as

  quotientH0ToChartSections =
     PNCoh.HR_linearEquiv_of_iso(f)
       ; Divisor.H0LinearEquiv(chartModule).

The previous H13 module proves the native degree-zero
`H0AddEquiv_comp_mk₀` identity for that SAME derived
cohomology and original module-sheaf morphism.

We now identify this ORIGINAL adapter, for ANY genuine
Cartier chart-iso f, with the independent intrinsic map

  quotientH0ToSections(E.ι^*N)
      ; originalRestrictedIntrinsicChartEquiv(f),

including both `RestrictScalars` wrappers. This is an
equality of actual original O_K-LINEAR equivalences,
not a determinant-class comparison or a supplied line map.

The result is specialized to the EXACT original omega and
its ACTUAL tensor-squared original sheaf with the same
Cartier divisor E. Hence the H12 intrinsic-H0 atlas
naturality diagrams now apply to the ORIGINAL S6 quotient
determinant adapter, rather than a parallel construction.

The next producer has to carry this exact equality through
the native B_v tensor cancellation and canonical F_v→K
semilinear generic map, to obtain the fixed-original-S6
determinantScalar equality between the two real local
Cartier bases. No global Mumford/DRR is asserted here.

UNCOMPILED SOURCE CANDIDATE; no Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh
open ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

/-- The actual S6 quotient H0 chart adapter, defined through
native cohomology on the original module sheaf, equals the
genuine intrinsic section comparison on the unchanged
original Cartier divisor E for ANY real sheaf chart f. -/
theorem quotientH0ToChartSections_eq_intrinsic
    (N : C.X.Modules)
    {ι : Type} {V : ι → E.D.Opens}
    (k : ChartCocycle V)
    (f : (Scheme.Modules.pullback E.ι).obj N ≅ chartModule V k) :
    quotientH0ToChartSections C E N k f =
      (quotientH0ToSections C E N).trans
        ((originalRestrictedIntrinsicChartEquiv (R := 𝓞 K) f)
          .restrictScalars (𝓞 K)) := by
  simpa only [quotientH0ToChartSections, quotientH0ToSections,
    originalRestrictedIntrinsicChartEquiv, LinearEquiv.trans_assoc]
    using
      (originalH0LinearEquiv_natural
        (baseHom (E.ι ≫ C.f))
        (fun _ => rfl) f)

/-- The NATIVE original S6 omega quotient H0-chart adapter
and the independently constructed intrinsic original omega
H0-to-chart map are literally the SAME O_K-linear map. -/
theorem originalOmegaNativeH0Chart_eq_intrinsic
    (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    quotientH0ToChartSections C E (omegaLine C).sheaf
      (originalOmegaCocycle C E a)
      (originalOmegaRestrictedChartIso C E a) =
        originalOmegaIntrinsicH0AtlasMap C E a := by
  exact quotientH0ToChartSections_eq_intrinsic C E
    (omegaLine C).sheaf
    (originalOmegaCocycle C E a)
    (originalOmegaRestrictedChartIso C E a)

/-- The identical native H0 comparison for the ACTUAL
original omega² tensor-squared Cartier quotient, retaining
the original sheafTensorIso/chartTensorIso normalization. -/
theorem originalOmegaSquaredNativeH0Chart_eq_intrinsic
    (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    quotientH0ToChartSections C E (omegaSquaredSheaf C)
      (originalOmegaSquaredCocycle C E a)
      (originalOmegaSquaredRestrictedChartIso C E a) =
        originalOmegaSquaredIntrinsicH0AtlasMap C E a := by
  exact quotientH0ToChartSections_eq_intrinsic C E
    (omegaSquaredSheaf C)
    (originalOmegaSquaredCocycle C E a)
    (originalOmegaSquaredRestrictedChartIso C E a)

end ArithCoh.Mumford.OriginalS6Divisor
