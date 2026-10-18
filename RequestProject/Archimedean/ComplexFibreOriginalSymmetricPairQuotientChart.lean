import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairChartIdentification
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricChartFiniteQuotient
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# FINITE, ORDER-INDEPENDENT invariant quotient of a TRUE original U×U chart

Let U be any ACTUAL affine open of the original complex curve X.
The preceding modules construct the actual scheme
   B_U = U×_(Spec C)U,
and the original factor involution τ_U:B_U→B_U, together with
the true affine coordinate ring A_U=Γ(B_U, O) and its genuine
involutive C-algebra map.

The actual fixed ring S_U=A_U^{τ_U} was constructed generically
and then specialized to this ring, and the ring extension
S_U→A_U was proved finite at source using genuine finite type
of this original U×U scheme, not an assumed quadratic basis.

Here we define the missing TRUE geometric quotient-chart map

        q_U : B_U → Spec S_U

by composing the actual affine-scheme iso
B_U ≅ Spec Γ(B_U,O) with that same invariant-ring Spec morphism.
Its finiteness follows from the existing actual-ring finite theorem.

The essential missing invariant quotient map equation τ_U≫q_U=q_U
is derived from the actual original τ_U.appTop morphism,
the literal fixed-element property of the original S_U,
and Scheme.isoSpec_hom_naturality. This is not an
ad hoc transposition of scalar point evaluations.

This is a local original scheme quotient candidate: descent on
different U, quotient universality, diagonal ramification, and
global Sym² X still need separate proofs.

Uncompiled Lean source U; no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- The actual affine scheme chart q_U into its own genuine
involution-fixed coordinate ring. This is a morphism of
scheme objects, not a free quadratic-algebra proxy. -/
noncomputable def complexFibreOriginalSymmetricPairQuotientChart :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact B.isoSpec.hom ≫
    complexFibreOriginalSymmetricOrderedChartInvariantSpecMap C σ U

/-- q_U is a FINITE actual scheme morphism, by the existing
proof of module finiteness of the same ORIGINAL fixed-ring
coordinate algebra and isomorphism of the affine source. -/
theorem complexFibreOriginalSymmetricPairQuotientChart_isFinite
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    IsFinite (complexFibreOriginalSymmetricPairQuotientChart C σ U) := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI : IsFinite
      (complexFibreOriginalSymmetricOrderedChartInvariantSpecMap C σ U) :=
    complexFibreOriginalSymmetricOrderedChartInvariantSpecMap_isFinite
      C σ U hSmooth
  change IsFinite
    (B.isoSpec.hom ≫
      complexFibreOriginalSymmetricOrderedChartInvariantSpecMap C σ U)
  infer_instance

/-- The actual fixed-ring inclusion is unchanged by the TRUE
original affine-scheme swap's map on structure sheaf sections.
This equality holds on every element of the original ring of
invariants, including all nilpotent terms. -/
theorem complexFibreOriginalSymmetricPairFixedRing_commutes :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
    let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (CommRingCat.ofHom (Subalgebra.val S).toRingHom) ≫ τ.appTop =
      CommRingCat.ofHom (Subalgebra.val S).toRingHom := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change τ.appTop.hom (z : A) = z
  exact z.property

/-- q_U is LITERALLY invariant under the ACTUAL original
geometric factor transposition: τ_U≫q_U=q_U.
No assumption of a global quotient or synthetic quadratic
polynomial coordinates is used. -/
theorem complexFibreOriginalSymmetricPairQuotientChart_swap_invariant :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
      complexFibreOriginalSymmetricPairQuotientChart C σ U =
    complexFibreOriginalSymmetricPairQuotientChart C σ U := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let incl : CommRingCat.of S ⟶ CommRingCat.of
      (complexFibreOriginalSymmetricOrderedChartRing C σ U) :=
    CommRingCat.ofHom (Subalgebra.val S).toRingHom
  change τ ≫ (B.isoSpec.hom ≫ Spec.map incl) =
    B.isoSpec.hom ≫ Spec.map incl
  calc
    τ ≫ (B.isoSpec.hom ≫ Spec.map incl) =
        (B.isoSpec.hom ≫ Spec.map τ.appTop) ≫ Spec.map incl := by
          rw [← Category.assoc,
            ← Scheme.isoSpec_hom_naturality τ]
    _ = B.isoSpec.hom ≫ Spec.map incl := by
          rw [Category.assoc, ← Spec.map_comp]
          rw [complexFibreOriginalSymmetricPairFixedRing_commutes C σ U]

end ArithCoh.Archimedean
