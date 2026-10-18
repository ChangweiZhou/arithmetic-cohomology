import RequestProject.Archimedean.ComplexFibreOriginalSymmetricLocalizedAlgebraSwap
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricInvariantLocalization
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Attach the ORIGINAL invariant quotient chart to its TRUE sheaf localization

Let U be an actual affine open of the original complex curve, B_U=U×_C U,
A_U=Γ(B_U,O), and τ_U the actual original factor transposition.
For an original section a∈A_U, n=a τ_U^*a is a fixed element and
O=D(n) the real affine basic open of the ORIGINAL B_U.

The previous module constructs the C-algebra structure on the literal
original Γ(O.toScheme,⊤), the ACTUAL restricted scheme swap, and
the real equivariant section restriction map A_U→Γ(O,⊤).

This module closes the remaining local algebra interface:
1. Install the algebra A_U→Γ(O,⊤) from the EXACT original
   open immersion O.ι.appTop (not a replacement abstract ring).
2. Derive the IsScalarTower C A_U Γ(O,⊤) coherence by applying
   original affineSectionScalarMap_pullback to the SAME curve and
   SAME complex structure morphism.
3. The pinned isLocalization_away_of_isAffine proves the actual
   ring of restricted original sections is localized at n.
4. The previously proved original equivariance supplies exactly
   the hypotheses of the generic invariant localization theorem.
5. Its output is a true canonical algebra equivalence
     Localization.Away (n:A_U^τ) ≃ₐ[A_U^τ] Γ(O,⊤)^(τ|_O).

This is a genuine original affine Zariski-LOCAL comparison,
including nilpotents and without dividing by two.
It does NOT yet construct the corresponding scheme map from
Spec Γ(O)^τ to Spec(A_U^τ), nor prove all quotient-chart
overlap cocycles, effective descent or global Sym² representability.

All source is U (uncompiled). No Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)
  (a : complexFibreOriginalSymmetricOrderedChartRing C σ U)

/-- The actual original sheaf restriction A_U→Γ(O,⊤),
with the source/target ℂ-actions induced by the same
base-geometry, is a TRUE scalar tower. -/
theorem complexFibreOriginalSymmetricNormOpen_isScalarTower :
    let X := complexFibreOriginalSymmetricOrderedChart C σ U
    let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
    let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
    let L := Γ(O.toScheme, ⊤)
    letI : Algebra ℂ A :=
      complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI : Algebra ℂ L :=
      complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
    letI : Algebra A L := O.ι.appTop.hom.toAlgebra
    IsScalarTower ℂ A L := by
  let X := complexFibreOriginalSymmetricOrderedChart C σ U
  let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let L := Γ(O.toScheme, ⊤)
  let f := complexFibreOriginalSymmetricOrderedChartToBase C σ U
  let fO := complexFibreOriginalSymmetricNormOpenToBase C σ U a
  letI : Algebra ℂ A :=
    complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI : Algebra ℂ L :=
    complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
  letI : Algebra A L := O.ι.appTop.hom.toAlgebra
  have hscalar :
      affineSectionScalarMap f ⊤ ≫ O.ι.appTop =
        affineSectionScalarMap fO ⊤ :=
    affineSectionScalarMap_pullback fO f O.ι rfl ⊤ ⊤ (by simp)
  have hscalar' :
      (algebraMap A L).comp (algebraMap ℂ A) =
        algebraMap ℂ L := by
    exact congrArg (fun g : CommRingCat.of ℂ ⟶ L => g.hom) hscalar
  exact IsScalarTower.of_algebraMap_eq' hscalar'.symm

/-- TRUE equivariance of the ORIGINAL localized sheaf
algebra map, in the exact orientation required by the
generic fixed-localization theorem. -/
theorem complexFibreOriginalSymmetricNormOpen_isScalarTower_swap
    (b : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
    complexFibreOriginalSymmetricNormOpenAlgSwap C σ U a
      (complexFibreOriginalSymmetricNormOpenRestrictionAlgHom C σ U a b) =
    complexFibreOriginalSymmetricNormOpenRestrictionAlgHom C σ U a
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U b) :=
  (complexFibreOriginalSymmetricNormOpenRestrictionAlgHom_swap C σ U a b).symm

/-- The EXACT original original affine restriction
from B_U to O=D(n) satisfies the required universal
localization predicate away from the SAME fixed norm n.
No synthetic localization ring is substituted. -/
theorem complexFibreOriginalSymmetricNormOpen_actualIsLocalization :
    let X := complexFibreOriginalSymmetricOrderedChart C σ U
    let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
    let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
    let L := Γ(O.toScheme, ⊤)
    letI : Algebra A L := O.ι.appTop.hom.toAlgebra
    IsLocalization.Away
      (complexFibreOriginalSymmetricChartOrbitNorm C σ U a : A) L := by
  let X := complexFibreOriginalSymmetricOrderedChart C σ U
  let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let L := Γ(O.toScheme, ⊤)
  letI : IsAffine X :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI : Algebra A L := O.ι.appTop.hom.toAlgebra
  exact isLocalization_away_of_isAffine _

/-- The LOCALIZATION OF THE ACTUAL INVARIANT QUOTIENT CHART
is canonically isomorphic to the invariant regular sections
on the ACTUAL original principal open D(n).

This is a real sheaf-origin construction. The scalar algebra
A_U^τ→Γ(O)^τ is the one induced by the literal original
open-immersion section restriction and the true two restricted
scheme involutions. No 2-invertibility, reducedness or
rank-two free quotient assumption enters. -/
noncomputable def complexFibreOriginalSymmetricNormOpen_fixedLocalizationEquiv :
    let X := complexFibreOriginalSymmetricOrderedChart C σ U
    let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
    let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
    let L := Γ(O.toScheme, ⊤)
    letI : Algebra ℂ A :=
      complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI : Algebra ℂ L :=
      complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
    letI : Algebra A L := O.ι.appTop.hom.toAlgebra
    letI : IsScalarTower ℂ A L :=
      complexFibreOriginalSymmetricNormOpen_isScalarTower C σ U a
    let τA := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
    let τL := complexFibreOriginalSymmetricNormOpenAlgSwap C σ U a
    let S := originalInvolutiveFixedSubalgebra τA
    let T := originalInvolutiveFixedSubalgebra τL
    letI : Algebra S T :=
      (originalInvolutiveFixedAlgebraMap τA τL
        (fun b => complexFibreOriginalSymmetricNormOpen_isScalarTower_swap
          C σ U a b)).toRingHom.toAlgebra
    Localization.Away
      (complexFibreOriginalSymmetricChartOrbitNorm C σ U a : S) ≃ₐ[S] T := by
  let X := complexFibreOriginalSymmetricOrderedChart C σ U
  let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let L := Γ(O.toScheme, ⊤)
  letI : Algebra ℂ A :=
    complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI : Algebra ℂ L :=
    complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
  letI : Algebra A L := O.ι.appTop.hom.toAlgebra
  letI : IsScalarTower ℂ A L :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower C σ U a
  let τA := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let τL := complexFibreOriginalSymmetricNormOpenAlgSwap C σ U a
  let S := originalInvolutiveFixedSubalgebra τA
  let T := originalInvolutiveFixedSubalgebra τL
  let hcompat : ∀ b : A,
      τL (algebraMap A L b) = algebraMap A L (τA b) :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower_swap C σ U a
  letI : Algebra S T :=
    (originalInvolutiveFixedAlgebraMap τA τL hcompat).toRingHom.toAlgebra
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
  letI : IsLocalization.Away (n : A) L :=
    complexFibreOriginalSymmetricNormOpen_actualIsLocalization C σ U a
  have hFixed : τA (n : A) = (n : A) := n.property
  letI : IsLocalization.Away n T :=
    originalInvolutiveFixedLocalization_isLocalization
      τA τL hcompat (n : A) hFixed
  exact IsLocalization.algEquiv
    (Submonoid.powers n) (Localization.Away n) T

end ArithCoh.Archimedean
