module

public import RequestProject.Mumford.OriginalS6CanonicalDivisorRatioChart

/-!
# Canonical changes of genuine original omega divisor atlases

A local finite-norm determinant is not a GLOBAL geometric Mumford
comparison until its source/target charts are identified coherently.
The original dualizing-sheaf producers in
`OriginalS6CanonicalDivisorNormInput` give ACTUAL sheaf isomorphisms

  omega|E ≅ chart(a),    omega^2|E ≅ chart2(a)

for every finite affine omega-atlas a of the SAME original curve.
Thus different atlases a,b have FORCED comparison maps

  chart(a) -> omega|E -> chart(b)

(and likewise for omega squared). This file constructs those
original sheaf maps, including the induced B-linear maps on their
ACTUAL divisor section modules. No arbitrary transition scalar or
new comparison-line isomorphism is supplied.

These are the genuine change-of-presentation arrows needed to apply
`FiniteNormGeometricNaturality` to the actual finite-divisor
multiplication. The remaining nontrivial coherence is that the
original squared-chart transitions are the tensor square of the
first-chart transitions **as multiplication maps**. Merely defining
the transitions here does not assert or prove that diagram, and does
not yet descend the norm determinant from local exterior powers.

SOURCE ONLY; no Lean compilation, CI, or proof audit was performed.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.SerreLambda ArithCoh.Geom

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

private noncomputable def originalAtlasAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalAtlasAlgebra C E

variable (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- Actual O_E-SHEAF map between two original omega atlas
presentations. The common middle object is the LITERAL
restriction of the original dualizing sheaf to the original
finite-flat divisor. No Picard choice or scalar is introduced. -/
noncomputable def originalOmegaAtlasSheafChange :
    chartModule (originalDivisorOpens C E a)
      (originalOmegaCocycle C E a) ≅
    chartModule (originalDivisorOpens C E b)
      (originalOmegaCocycle C E b) :=
  (originalOmegaRestrictedChartIso C E a).symm ≪≫
    (originalOmegaRestrictedChartIso C E b)

/-- The analogous ORIGINAL omega-squared transition, between the
SAME tensor-square sheaf on both charts. -/
noncomputable def originalOmegaSquaredAtlasSheafChange :
    chartModule (originalDivisorOpens C E a)
      (originalOmegaSquaredCocycle C E a) ≅
    chartModule (originalDivisorOpens C E b)
      (originalOmegaSquaredCocycle C E b) :=
  (originalOmegaSquaredRestrictedChartIso C E a).symm ≪≫
    (originalOmegaSquaredRestrictedChartIso C E b)

/-- The original omega sheaf atlas change is the identity when
both charts are the same. -/
theorem originalOmegaAtlasSheafChange_self :
    originalOmegaAtlasSheafChange C E a a =
      Iso.refl (chartModule (originalDivisorOpens C E a)
        (originalOmegaCocycle C E a)) := by
  simp [originalOmegaAtlasSheafChange]

/-- The original omega-squared sheaf atlas change is likewise the
identity, including the *same* original squared cocycle. -/
theorem originalOmegaSquaredAtlasSheafChange_self :
    originalOmegaSquaredAtlasSheafChange C E a a =
      Iso.refl (chartModule (originalDivisorOpens C E a)
        (originalOmegaSquaredCocycle C E a)) := by
  simp [originalOmegaSquaredAtlasSheafChange]

/-- Actual B-linear transport between the omega|E chart-section
modules used by the local finite-norm comparison. The maps are the
global-section functor applied to the ORIGINAL sheaf comparison.
RestrictScalars changes neither sections nor their B-linear map. -/
noncomputable def originalOmegaAtlasSectionChange :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaCocycle C E a), ⊤)
      ≃ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E b)
        (originalOmegaCocycle C E b), ⊤) :=
  (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) _).trans
    ((appLinearEquiv (originalOmegaAtlasSheafChange C E a b) ⊤).trans
      (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) _).symm)

/-- Actual B-linear section transport for the ORIGINAL omega-squared
restricted sheaf, not an independently chosen norm-line map. -/
noncomputable def originalOmegaSquaredAtlasSectionChange :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaSquaredCocycle C E a), ⊤)
      ≃ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E b)
        (originalOmegaSquaredCocycle C E b), ⊤) :=
  (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) _).trans
    ((appLinearEquiv (originalOmegaSquaredAtlasSheafChange C E a b) ⊤).trans
      (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) _).symm)

/-- The original omega atlas changes satisfy the genuine three-chart
cocycle on the sheaf itself; this is categorical inverse cancellation
through the SAME intermediate geometric sheaf. -/
theorem originalOmegaAtlasSheafChange_trans
    (c : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    (originalOmegaAtlasSheafChange C E a b) ≪≫
      (originalOmegaAtlasSheafChange C E b c) =
        originalOmegaAtlasSheafChange C E a c := by
  simp [originalOmegaAtlasSheafChange, Category.assoc]

/-- The SAME three-chart cocycle for the actual omega-squared sheaf. -/
theorem originalOmegaSquaredAtlasSheafChange_trans
    (c : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    (originalOmegaSquaredAtlasSheafChange C E a b) ≪≫
      (originalOmegaSquaredAtlasSheafChange C E b c) =
        originalOmegaSquaredAtlasSheafChange C E a c := by
  simp [originalOmegaSquaredAtlasSheafChange, Category.assoc]

end ArithCoh.Mumford.OriginalS6Divisor
