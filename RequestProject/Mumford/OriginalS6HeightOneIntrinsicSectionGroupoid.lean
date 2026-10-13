module

public import RequestProject.Mumford.OriginalS6AtlasIntrinsicSectionComparison
public import RequestProject.Mumford.OriginalS6HeightOneAtlasChangeGroupoid

/-!
# G1.9: the real height-one atlas changes factor through intrinsic sections

The original S6 finite Cartier divisor E comes from the actual original
LCI arithmetic curve C. Its coefficient algebra is B=Gamma(E,O_E).
For any finite affine omega atlas a, the sheaf isomorphism
  E^* omega_C ≅ chart(a)
gives a true B-linear equivalence on global sections:
  intrinsicOmegaSections(E) ≃_B P(a).

The previous file proves that the original a->b chart-section map
is exactly the comparison induced by these two maps through the
SAME intrinsic sheaf. Here we perform this comparison over B, with
the required original O_K restriction-of-scalars wrappers and then
base-change to the true height-one finite Cartier algebra
  B_v = (O_K)_v tensor_(O_K) B.

The resulting local equality is an actual B_v-LINEAR MAP equation:
  atlasChange(a,b)_v
     = intrinsicChart(a)_v^(-1) ; intrinsicChart(b)_v,
and identically for the original omega-squared sheaf.

This is the precise normalization of the arbitrary OUTER atlas
arrows (a -> mixed and swapped-mixed -> b). The same intrinsic
section is transported, and the maps inherit the three-atlas
cocycle without choosing a determinant or norm scalar.

The one independent multiplication issue is NOW precisely
identified: show that the two original chart multiplications
induce the SAME multiplication on intrinsic E^*omega sections
after conjugating by the explicit intrinsicChart equivalences.
Only after that can the G1.9 positive norm maps be equated over
independent original atlases and glued globally.

Uncompiled source candidates; no Lean/Lake/Actions or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section AbstractIntrinsicSectionComparison

variable {Y : Scheme.{0}} {R : Type*}
  [CommRing R] [Algebra R Γ(Y, ⊤)]
  {L M N : Y.Modules}

/-- The genuine B-linear action of one original sheaf chart
presentation on the SAME underlying global sections, with an
explicit restriction-of-scalars to the original arithmetic R. -/
noncomputable def originalRestrictedIntrinsicChartEquiv (f : L ≅ M) :
    RestrictScalars R Γ(Y, ⊤) Γ(L, ⊤) ≃ₗ[Γ(Y, ⊤)]
      RestrictScalars R Γ(Y, ⊤) Γ(M, ⊤) :=
  (rsLinearEquiv R Γ(Y, ⊤) Γ(L, ⊤)).trans
    ((appLinearEquiv f ⊤).trans
      (rsLinearEquiv R Γ(Y, ⊤) Γ(M, ⊤)).symm)

/-- EXACT original chart comparison between two geometrically
given presentations f,g of the SAME sheaf L. The source and
target are genuine R-restricted sections, not independent lines. -/
theorem originalRestrictedIntrinsicChartEquiv_change
    (f : L ≅ M) (g : L ≅ N) :
    (originalRestrictedIntrinsicChartEquiv (R := R) f).symm.trans
      (originalRestrictedIntrinsicChartEquiv (R := R) g) =
    (rsLinearEquiv R Γ(Y, ⊤) Γ(M, ⊤)).trans
      ((appLinearEquiv (f.symm ≪≫ g) ⊤).trans
        (rsLinearEquiv R Γ(Y, ⊤) Γ(N, ⊤)).symm) := by
  apply LinearEquiv.ext
  intro x
  have h := originalAppLinearEquiv_intrinsic_change f g ⊤
  simp only [originalRestrictedIntrinsicChartEquiv,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_apply_symm, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply] at *
  exact LinearEquiv.congr_fun h _

end AbstractIntrinsicSectionComparison

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The actual original omega|E global section module, without any
choice of affine atlas or determinant basis. -/
abbrev originalIntrinsicOmegaSections :=
  RestrictScalars (𝓞 K) Γ(E.D, ⊤)
    Γ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf, ⊤)

/-- The corresponding true tensor-squared original sheaf sections. -/
abbrev originalIntrinsicOmegaSquaredSections :=
  RestrictScalars (𝓞 K) Γ(E.D, ⊤)
    Γ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C), ⊤)

/-- The actual B-linear intrinsic omega section to chart(a)
equivalence, made from the same original restricted sheaf. -/
noncomputable def originalIntrinsicOmegaChartEquiv :
    originalIntrinsicOmegaSections C E ≃ₗ[Γ(E.D, ⊤)]
      originalOmegaCoefficientModule C E a :=
  originalRestrictedIntrinsicChartEquiv
    (R := 𝓞 K) (originalOmegaRestrictedChartIso C E a)

/-- The actual B-linear omega² intrinsic-to-chart isomorphism. -/
noncomputable def originalIntrinsicOmegaSquaredChartEquiv :
    originalIntrinsicOmegaSquaredSections C E ≃ₗ[Γ(E.D, ⊤)]
      originalOmegaSquaredCoefficientModule C E a :=
  originalRestrictedIntrinsicChartEquiv
    (R := 𝓞 K) (originalOmegaSquaredRestrictedChartIso C E a)

/-- The original arbitrary atlas section arrow a->b is LITERALLY
the intrinsic identity expressed in the two original omega
chart-coordinate systems. -/
theorem originalOmegaAtlasSectionChange_eq_intrinsic :
    originalOmegaAtlasSectionChange C E a b =
      (originalIntrinsicOmegaChartEquiv C E a).symm.trans
        (originalIntrinsicOmegaChartEquiv C E b) := by
  exact (originalRestrictedIntrinsicChartEquiv_change
    (R := 𝓞 K)
    (originalOmegaRestrictedChartIso C E a)
    (originalOmegaRestrictedChartIso C E b)).symm

/-- The same exact intrinsic normalization for the squared
dualizing sheaf. In particular the two original atlas
changes cannot introduce unrelated generic scalar choices. -/
theorem originalOmegaSquaredAtlasSectionChange_eq_intrinsic :
    originalOmegaSquaredAtlasSectionChange C E a b =
      (originalIntrinsicOmegaSquaredChartEquiv C E a).symm.trans
        (originalIntrinsicOmegaSquaredChartEquiv C E b) := by
  exact (originalRestrictedIntrinsicChartEquiv_change
    (R := 𝓞 K)
    (originalOmegaSquaredRestrictedChartIso C E a)
    (originalOmegaSquaredRestrictedChartIso C E b)).symm

variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalHeightOnePrime : v.asIdeal.IsPrime := v.isPrime

/-- REAL B_v-linear intrinsic original omega sections to their
localized chart(a) presentation. This is scalar extension of
the preceding ACTUAL sheaf-section map, not a chosen comparison
of arbitrary invertible modules. -/
noncomputable def originalHeightOneIntrinsicOmegaChartEquiv :
    (originalBAtPrime C E a v ⊗[Γ(E.D, ⊤)]
      originalIntrinsicOmegaSections C E)
      ≃ₗ[originalBAtPrime C E a v]
      originalPOverLocalB C E a v :=
  coefficientChangeBaseChange
    (A := originalBAtPrime C E a v)
    (originalIntrinsicOmegaChartEquiv C E a)

/-- The analogous intrinsic original omega² H0 comparison after
scalar extension to the same true finite Cartier algebra B_v. -/
noncomputable def originalHeightOneIntrinsicOmegaSquaredChartEquiv :
    (originalBAtPrime C E a v ⊗[Γ(E.D, ⊤)]
      originalIntrinsicOmegaSquaredSections C E)
      ≃ₗ[originalBAtPrime C E a v]
      originalTOverLocalB C E a v :=
  coefficientChangeBaseChange
    (A := originalBAtPrime C E a v)
    (originalIntrinsicOmegaSquaredChartEquiv C E a)

/-- The real original height-one B_v-linear omega atlas change
is the conjugate of IDENTITY on the localized intrinsic sheaf
section module, with the full original B_v-algebra action. -/
theorem originalOmegaHeightOneAtlasChange_eq_intrinsic :
    originalOmegaHeightOneAtlasChange C E a b v =
      (originalHeightOneIntrinsicOmegaChartEquiv C E a v).symm.trans
        (originalHeightOneIntrinsicOmegaChartEquiv C E b v) := by
  unfold originalOmegaHeightOneAtlasChange
    originalHeightOneIntrinsicOmegaChartEquiv
    coefficientChangeBaseChange
  rw [originalOmegaAtlasSectionChange_eq_intrinsic C E a b]
  rw [LinearEquiv.baseChange_trans,
    LinearEquiv.baseChange_symm]

/-- Same true original B_v-localized identity for omega² chart
sections, again obtained from one unchanged intrinsic sheaf. -/
theorem originalOmegaSquaredHeightOneAtlasChange_eq_intrinsic :
    originalOmegaSquaredHeightOneAtlasChange C E a b v =
      (originalHeightOneIntrinsicOmegaSquaredChartEquiv C E a v).symm.trans
        (originalHeightOneIntrinsicOmegaSquaredChartEquiv C E b v) := by
  unfold originalOmegaSquaredHeightOneAtlasChange
    originalHeightOneIntrinsicOmegaSquaredChartEquiv
    coefficientChangeBaseChange
  rw [originalOmegaSquaredAtlasSectionChange_eq_intrinsic C E a b]
  rw [LinearEquiv.baseChange_trans,
    LinearEquiv.baseChange_symm]

end ArithCoh.Mumford.OriginalS6Divisor
