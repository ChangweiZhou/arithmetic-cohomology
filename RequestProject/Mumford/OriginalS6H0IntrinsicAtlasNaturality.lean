module

public import RequestProject.Mumford.OriginalS6HeightOneIntrinsicSectionGroupoid
public import RequestProject.Mumford.OriginalS6DivisorSectionCoordinates

/-!
# H12: ORIGINAL S6 Cartier H0 atlas maps are natural through one intrinsic sheaf

The remaining semilinear F_v-to-K determinant comparison needs an
actual commutative diagram for the original geometric modules:
H0(E,omega|E) and H0(E,omega^2|E) are FIXED modules of the
original arithmetic curve and finite flat Cartier divisor.
Their atlas-dependent coefficient presentations are not
independent vector spaces with freely chosen identifications.

The previous source modules already constructed:
  * quotientH0ToSections : the ORIGINAL S6 H0 to true Cartier
    sheaf sections of the SAME original line, with O_K action;
  * originalIntrinsicOmegaChartEquiv and its omega² analogue,
    B-linear equivalences from true intrinsic Cartier sections
    to each actual atlas coefficient module;
  * originalOmegaAtlasSectionChange_eq_intrinsic and its
    squared counterpart: both atlas changes are the SAME
    original intrinsic sheaf section expressed in new frames.

Here we combine those ORIGINAL producers, with no supplied
comparison iso, into the exact O_K-linear maps

  H0(E,omega) --j_a--> P(a),   H0(E,omega²) --j²_a--> T(a),

and derive the naturality identities for ANY two unrelated
original finite affine atlases a,b:

    j_a ; originalOmegaAtlasSectionChange(a,b) = j_b,
    j²_a ; originalOmegaSquaredAtlasSectionChange(a,b) = j²_b.

This is the real non-determinant structural input required for
the H12 semilinear determinant theorem: the original H0 vector
space is unchanged and no atlas-change scalar is inserted.

The exact next attachment is to identify these explicit
intrinsic-H0 maps with the pre-existing S6
`quotientH0ToChartSections` maps and their native localization
`originalOmegaH0ToLocalAlgebraSections`, including the true
algebraModuleBaseChange cancellation. That is a separate
API/naturality equality, not a determinant hypothesis.

Uncompiled source candidates; NO Lean/Lake/Actions or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

/-- The actual ORIGINAL H0(E,omega|E) to omega-chart
coefficient map, factored through the SAME intrinsic
Cartier omega sections rather than a chosen generic basis. -/
noncomputable def originalOmegaIntrinsicH0AtlasMap :
    HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0
        ≃ₗ[𝓞 K] originalOmegaCoefficientModule C E a :=
  (quotientH0ToSections C E (omegaLine C).sheaf).trans
    ((originalIntrinsicOmegaChartEquiv C E a).restrictScalars (𝓞 K))

/-- The same ORIGINAL S6 source module H0(E,omega²|E),
not a separately chosen second square line, is sent to its
actual product-chart coefficients through the intrinsic
squared sheaf section module. -/
noncomputable def originalOmegaSquaredIntrinsicH0AtlasMap :
    HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0
        ≃ₗ[𝓞 K] originalOmegaSquaredCoefficientModule C E a :=
  (quotientH0ToSections C E (omegaSquaredSheaf C)).trans
    ((originalIntrinsicOmegaSquaredChartEquiv C E a).restrictScalars (𝓞 K))

/-- **Original S6 omega H0 diagram**, independent of arbitrary
finite affine frame atlases.

This uses the PREVIOUSLY PROVED genuine intrinsic atlas
section change, and therefore the original H0 source
and every actual global Cartier section remain unchanged. -/
theorem originalOmegaIntrinsicH0AtlasMap_natural :
    (originalOmegaIntrinsicH0AtlasMap C E a).trans
      ((originalOmegaAtlasSectionChange C E a b).restrictScalars (𝓞 K)) =
        originalOmegaIntrinsicH0AtlasMap C E b := by
  apply LinearEquiv.ext
  intro x
  simp only [originalOmegaIntrinsicH0AtlasMap,
    LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  rw [originalOmegaAtlasSectionChange_eq_intrinsic C E a b]
  simp only [LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- The same EXACT original H0 naturality for the actual
squared dualizing sheaf, with the true original
sheafTensorIso/chartTensorIso normalization preserved. -/
theorem originalOmegaSquaredIntrinsicH0AtlasMap_natural :
    (originalOmegaSquaredIntrinsicH0AtlasMap C E a).trans
      ((originalOmegaSquaredAtlasSectionChange C E a b).restrictScalars (𝓞 K)) =
        originalOmegaSquaredIntrinsicH0AtlasMap C E b := by
  apply LinearEquiv.ext
  intro x
  simp only [originalOmegaSquaredIntrinsicH0AtlasMap,
    LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  rw [originalOmegaSquaredAtlasSectionChange_eq_intrinsic C E a b]
  simp only [LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

end ArithCoh.Mumford.OriginalS6Divisor
