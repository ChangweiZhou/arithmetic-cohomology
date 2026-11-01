import RequestProject.Archimedean.ComplexFibreOriginalSymmetricLocalAffineUniversal
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSwap
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientDiagram
import Mathlib.AlgebraicGeometry.Gluing

/-!
# The original LOCAL affine quotient universal maps form an ACTUAL cocone

Let B=X_C×_ℂX_C be the ORIGINAL ordered pair scheme and
τ_B:B→B its genuine transposition. Let
  f:B→Spec R
be a scheme morphism invariant under τ_B, where R is
ANY commutative ring, with no imposed ℂ-algebra structure.

The same original chart immersion j_U:B_U=U×_ℂU→B
restricts f to an actual scheme map f_U=j_U≫f.
The true original scheme swap identity
  τ_U≫j_U=j_U≫τ_B
implies τ_U≫f_U=f_U as WHOLE scheme morphisms.
The original local affine-target quotient theorem
(iteration 67) therefore produces a unique
  \bar f_U:Q_U=Spec Γ(B_U)^τ_U→Spec R
with q_U≫\bar f_U=f_U.

This module proves these exact local factors respect the
REAL original nested quotient transitions
t_UV:Q_U→Q_V, for ALL affine opens U⊆V.
The key is the SAME original q/r/t scheme square and
original source nested atlas restriction. Factorization
uniqueness of q_U into the affine target then yields

  t_UV≫\bar f_V = \bar f_U

as genuine SCHEME morphisms. These maps constitute an
actual cocone of the existing original Q-diagram into
Spec R. The next iteration uses its actual scheme colimit
to construct the GLOBAL \bar f:𝒬_glued→Spec R and proves
q≫\bar f=f and uniqueness.

No global categorical quotient into arbitrary schemes
is asserted. Source U only, no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {R : Type*} [CommRing R]
  (f : complexFibreOriginalOrderedPairBase C σ ⟶ Spec (CommRingCat.of R))
  (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f)

/-- Restrict an ACTUAL global original swap-invariant affine-target
morphism to the SAME true original affine ordered-pair chart.
This is a literal equality of scheme morphisms, not just
a pointwise covariance relation. -/
theorem complexFibreOriginalSymmetricGlobalAffineChart_fixed
    (U : (complexFibre C σ).affineOpens) :
    complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
      (complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫ f) =
    complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫ f := by
  let j := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let τU := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  let τB := complexFibreOriginalOrderedPairSwap C σ
  calc
    τU ≫ (j ≫ f) = (τU ≫ j) ≫ f := by rw [Category.assoc]
    _ = (j ≫ τB) ≫ f := by
      rw [complexFibreOriginalSymmetricOrderedChartSwap_natural C σ U]
    _ = j ≫ (τB ≫ f) := by rw [Category.assoc]
    _ = j ≫ f := by rw [hf]

/-- The UNIQUE local affine-target factor of the restriction
of the SAME original global f to B_U along the actual
local invariant q_U. -/
noncomputable def complexFibreOriginalSymmetricGlobalAffineChartFactor
    (U : (complexFibre C σ).affineOpens) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    originalInvolutiveAffineQuotient
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) ⟶
      Spec (CommRingCat.of R) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact complexFibreOriginalSymmetricLocalAffineTargetFactor C σ U
    (complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫ f)
    (complexFibreOriginalSymmetricGlobalAffineChart_fixed C σ f hf U)

/-- Local original q_U normalization of the same f:
the factor is a genuine SCHEME-morphism identity, and
not simply an equality of invariant coordinate values. -/
theorem complexFibreOriginalSymmetricGlobalAffineChartFactor_fac
    (U : (complexFibre C σ).affineOpens) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
      complexFibreOriginalSymmetricGlobalAffineChartFactor C σ f hf U =
    complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫ f := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact complexFibreOriginalSymmetricLocalAffineTargetFactor_fac C σ U
    (complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫ f)
    (complexFibreOriginalSymmetricGlobalAffineChart_fixed C σ f hf U)

/-- The original local affine-target factors form a NATURAL
family under ALL genuine nested affine curve opens U⊆V,
using the actual original q/r/t square and strict
uniqueness against affine target Spec R. -/
theorem complexFibreOriginalSymmetricGlobalAffineChartFactor_natural
    {U V : (complexFibre C σ).affineOpens} (hUV : U.1 ≤ V.1) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricQuotientTransition C σ hUV ≫
      complexFibreOriginalSymmetricGlobalAffineChartFactor C σ f hf V =
    complexFibreOriginalSymmetricGlobalAffineChartFactor C σ f hf U := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let qV := complexFibreOriginalSymmetricPairQuotientChart C σ V
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let fU := complexFibreOriginalSymmetricGlobalAffineChartFactor C σ f hf U
  let fV := complexFibreOriginalSymmetricGlobalAffineChartFactor C σ f hf V
  apply complexFibreOriginalSymmetricLocalAffineTarget_cancel C σ U
    (t ≫ fV) fU
  calc
    qU ≫ (t ≫ fV) = (qU ≫ t) ≫ fV := by rw [Category.assoc]
    _ = (r ≫ qV) ≫ fV := by
      rw [complexFibreOriginalSymmetricQuotientTransition_square C σ hUV]
    _ = r ≫ (qV ≫ fV) := by rw [Category.assoc]
    _ = r ≫ (complexFibreOriginalSymmetricOrderedChartToPair C σ V ≫ f) := by
      rw [complexFibreOriginalSymmetricGlobalAffineChartFactor_fac C σ f hf V]
    _ = (r ≫ complexFibreOriginalSymmetricOrderedChartToPair C σ V) ≫ f := by
      rw [Category.assoc]
    _ = complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫ f := by
      rw [complexFibreOriginalSymmetricOrderedChartRestrict_toPair C σ hUV]
    _ = qU ≫ fU :=
      (complexFibreOriginalSymmetricGlobalAffineChartFactor_fac C σ f hf U).symm

/-- ACTUAL cocone of the original invariant quotient SCHEME diagram
into arbitrary affine Spec R, formed by its strictly natural
LOCAL invariant factors. Not yet a GLOBAL quotient proof. -/
noncomputable def complexFibreOriginalSymmetricGlobalAffineTargetCocone :
    Cocone (complexFibreOriginalSymmetricQuotientDiagram C σ) where
  pt := Spec (CommRingCat.of R)
  ι := {
    app U := by
      letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      exact complexFibreOriginalSymmetricGlobalAffineChartFactor C σ f hf U
    naturality := by
      intro U V h
      simpa [complexFibreOriginalSymmetricQuotientDiagram] using
        (complexFibreOriginalSymmetricGlobalAffineChartFactor_natural C σ f hf h.le)
  }

end ArithCoh.Archimedean
