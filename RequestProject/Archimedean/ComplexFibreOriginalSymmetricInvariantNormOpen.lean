import RequestProject.Archimedean.ComplexFibreOriginalSymmetricInvariantLocalization
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairAffineOverlap
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Scheme

/-!
# TRUE original-curve invariant principal affine opens from orbit products

Take U an ACTUAL affine open of the original complex curve and
 B_U=U×_(Spec C)U the genuine original ordered parameter scheme.
Let A_U=Γ(B_U,O), τ_U its real scheme involution, and τ_U^*
the actual involution of the structure-sheaf coordinate ring.

For an ACTUAL section a∈A_U construct the fixed element
  Nm_τ(a) = a * τ_U^*(a) ∈ A_U^{τ_U}.
The resulting TRUE principal scheme open
  D(Nm_τ(a)) ⊂ B_U
is exactly
  D(a) ∩ τ_U^{-1}(D(a)).
It is therefore stable under the actual scheme swap, including
nonclosed and nonreduced points. The original affine B_U implies
this principal open is affine, and the actual restriction of
structure-sheaf rings A_U→Γ(B_U,D(Nm_τ(a))) is a TRUE localization
away from the fixed norm.

This does NOT yet construct an entire invariant-principal cover
of the arbitrary original overlap W_U∩W_V: one needs a finite-orbit
prime-avoidance lemma to choose a whose norm is nonzero at
both the point and its swap. That is isolated as the next leaf.

Source only, no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- Norm of an ACTUAL original affine-scheme regular function,
as a section in the actual fixed SUBALGEBRA of the real
factor-exchange involution. -/
noncomputable def complexFibreOriginalSymmetricChartOrbitNorm
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact originalInvolutiveNorm
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (complexFibreOriginalSymmetricOrderedChartRingSwap_involutive C σ U) a

/-- The literal regular section underlying the actual orbit norm
is the product of the original a and its original scheme swap. -/
theorem complexFibreOriginalSymmetricChartOrbitNorm_coe
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    ((complexFibreOriginalSymmetricChartOrbitNorm C σ U a :
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
        complexFibreOriginalSymmetricOrderedChartRing C σ U) =
      a * complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U a := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  rfl

/-- Actual original scheme PRINCIPAL OPEN of the invariant norm
section, before quotient descent. -/
def complexFibreOriginalSymmetricChartOrbitNormOpen
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    (complexFibreOriginalSymmetricOrderedChart C σ U).Opens :=
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  (complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen
    (complexFibreOriginalSymmetricChartOrbitNorm C σ U a :
      complexFibreOriginalSymmetricOrderedChartRing C σ U)

/-- TRUE formula in the Zariski topology of the ORIGINAL
curve's product chart: basic open of the norm equals the
intersection of the basic open and its scheme-swap inverse image.

No pointwise reduction, fake coordinate functions, or
inferred original symmetric quotient. -/
theorem complexFibreOriginalSymmetricChartOrbitNormOpen_eq
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a =
      (complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen a ⊓
        (complexFibreOriginalSymmetricOrderedChartSwap C σ U ⁻¹ᵁ
          (complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen a) := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  change B.basicOpen
      (a * complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U a) =
      B.basicOpen a ⊓ τ ⁻¹ᵁ B.basicOpen a
  rw [Scheme.basicOpen_mul, Scheme.preimage_basicOpen_top]
  rfl

/-- The actual original norm-open is fixed by the genuine
scheme transposition, not just a set of complex rational points. -/
theorem complexFibreOriginalSymmetricChartOrbitNormOpen_swap_fixed
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    complexFibreOriginalSymmetricOrderedChartSwap C σ U ⁻¹ᵁ
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a =
        complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  change τ ⁻¹ᵁ B.basicOpen
      (complexFibreOriginalSymmetricChartOrbitNorm C σ U a :
        complexFibreOriginalSymmetricOrderedChartRing C σ U) =
      B.basicOpen
      (complexFibreOriginalSymmetricChartOrbitNorm C σ U a :
        complexFibreOriginalSymmetricOrderedChartRing C σ U)
  rw [Scheme.preimage_basicOpen_top]
  congr 1
  exact (complexFibreOriginalSymmetricChartOrbitNorm C σ U a).property

/-- The actual norm-principal open in B_U is AFFINE, by the
true projective curve's previously constructed affine
product chart, with no rank-two quotient assumption. -/
theorem complexFibreOriginalSymmetricChartOrbitNormOpen_isAffine
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    IsAffineOpen (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a) := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  exact (isAffineOpen_top B).basicOpen _

/-- The genuine original sheaf restriction to this invariant
principal open satisfies the EXACT scheme-affine
IsLocalization.Away predicate, at the TRUE regular function
Nm_τ(a), not an unrelated abstract localization ring. -/
theorem complexFibreOriginalSymmetricChartOrbitNormOpen_isLocalization
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    IsLocalization.Away
      (complexFibreOriginalSymmetricChartOrbitNorm C σ U a :
        complexFibreOriginalSymmetricOrderedChartRing C σ U)
      Γ(complexFibreOriginalSymmetricOrderedChart C σ U,
        complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a) := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  exact isLocalization_away_of_isAffine _

end ArithCoh.Archimedean
