import RequestProject.Archimedean.ComplexFibreOriginalSymmetricAffineTargetCoefficients
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Actual original local symmetric quotient factors every invariant affine-target map

The original Faltings local quotient is a genuine morphism of schemes
  q_U : B_U = U×_ℂ U → Q_U = Spec Γ(B_U,O)^τ_U
where the fixed subalgebra is that of the actual scheme
factor-exchange involution τ_U, with all nilpotent terms retained.

Iterations 64–65 produce respectively:
- unique factorization of a ring map R→Γ(B_U,O) fixed by τ_U
  through the true fixed subalgebra S_U;
- the *actual ΓSpec-adjunction* ring map φ_f induced by a
  genuine scheme morphism f:B_U→Spec R, and its strict
  invariance whenever τ_U≫f=f as scheme morphisms.

This module attaches those two genuine producers:
for ANY commutative R, with no chosen ℂ-algebra on R,
construct the ACTUAL scheme map
   fbar:Q_U=Spec S_U → Spec R
induced by the exact fixed-subalgebra ring lift
R→S_U, and prove the SCHEME-MORPHISM identity
   q_U≫fbar=f.

The equality is obtained by the true q_U definition
B_U.isoSpec.hom≫Spec.map(S_U↪Γ(B_U)), the original
ring-lift coefficient equality, contravariance of Spec
and the actual pinned ΓSpec reconstruction. It is
not merely equality on complex rational points.

A separate next source will prove uniqueness of this
scheme factorization using Spec faithfulness and
injectivity of the original fixed-subalgebra inclusion;
global categorical quotient universality remains open.

No Lean/Lake/CI; source-level U candidate only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- The unique prospective factor of f through the
SAME ACTUAL ORIGINAL local fixed-ring quotient Q_U,
constructed using the real ΓSpec coefficients of f.

The target ring R is arbitrary; the factor is a map of
ordinary schemes, not assumed to preserve ℂ structure. -/
noncomputable def complexFibreOriginalSymmetricLocalAffineTargetFactor
    {R : Type*} [CommRing R]
    (f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      Spec (CommRingCat.of R))
    (hf : complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫ f = f) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    originalInvolutiveAffineQuotient
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) ⟶
        Spec (CommRingCat.of R) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let φ := complexFibreOriginalSymmetricAffineTargetRingMap C σ U f
  let hφ := complexFibreOriginalSymmetricAffineTargetRingMap_fixed_all C σ U f hf
  exact Spec.map (CommRingCat.ofHom
    (originalInvolutiveFixedSubalgebra_ringLift τ φ hφ))

/-- An ACTUAL ORIGINAL SCHEME FACTORIZATION of every
invariant f:B_U→Spec R through the SAME local finite quotient q_U.

This is a global morphism equality on the original affine
product scheme, using the adjunction's genuine triangular
identity rather than the false shortcut B_U = Spec Γ(B_U). -/
theorem complexFibreOriginalSymmetricLocalAffineTargetFactor_fac
    {R : Type*} [CommRing R]
    (f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      Spec (CommRingCat.of R))
    (hf : complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫ f = f) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
      complexFibreOriginalSymmetricLocalAffineTargetFactor C σ U f hf = f := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let S := originalInvolutiveFixedSubalgebra τ
  let φ := complexFibreOriginalSymmetricAffineTargetRingMap C σ U f
  let hφ := complexFibreOriginalSymmetricAffineTargetRingMap_fixed_all C σ U f hf
  let ψ := originalInvolutiveFixedSubalgebra_ringLift τ φ hφ
  let incl : CommRingCat.of S ⟶ CommRingCat.of
      (complexFibreOriginalSymmetricOrderedChartRing C σ U) :=
    CommRingCat.ofHom (Subalgebra.val S).toRingHom
  have hψ : CommRingCat.ofHom ψ ≫ incl = CommRingCat.ofHom φ := by
    apply CommRingCat.hom_ext
    exact originalInvolutiveFixedSubalgebra_ringLift_comp τ φ hφ
  change
    (B.isoSpec.hom ≫ Spec.map incl) ≫
      Spec.map (CommRingCat.ofHom ψ) = f
  calc
    (B.isoSpec.hom ≫ Spec.map incl) ≫
        Spec.map (CommRingCat.ofHom ψ) =
      B.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ ≫ incl) := by
        rw [Category.assoc, ← Spec.map_comp]
    _ = B.isoSpec.hom ≫
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop) := by
          rw [hψ]
          rfl
    _ = f := originalAffineScheme_specMap_appTop_reconstruct f

end ArithCoh.Archimedean
