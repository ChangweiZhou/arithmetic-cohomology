
import RequestProject.Archimedean.OriginalConormalAffineCotangentExact
import RequestProject.Archimedean.OriginalConormalDifferentialKernelNormalization
import RequestProject.Archimedean.ClosedImmersionKaehlerProjection

/-!
# The actual algebraic cotangent presentation on a geometric closed-immersion chart

For a genuine closed immersion i : X ↪ Y over Spec R and a genuine
AFFINE OPEN U ⊆ Y, the chart section map
  i.app U : Γ(Y,U) → Γ(X, i⁻¹ U)
is the original surjection. The two R-actions here are induced by the
ORIGINAL structure morphisms gY and gX, not transported arbitrarily.

The commuting geometric square proves that this section map is an
R-ALGEBRA map. It therefore gives a genuine `Algebra.Extension`,
whose ambient ring, ideal kernel, cotangent complex, and projection
are literally those of the original affine closed immersion. The
existing original affine kernel exactness is instantiated here without
postulating a presentation or an exactness property.

This is a bridge between the actual geometric chart ring and the
cotangent-complex object. The final comparison of the derivative under
`originalConormalAffineTensorIso` to the restricted ORIGINAL
conormal SHEAF morphism is separate; global sheaf exactness and
adjunction are not asserted. No compilation / axiom audit was run.
-/


set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical AnthropicKaehlerPullback
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
  (gY : Y ⟶ Spec (CommRingCat.of R))
  (gX : X ⟶ Spec (CommRingCat.of R))
  (i : X ⟶ Y) (hi : i ≫ gY = gX)

private def originalAmbientChartAlgebra (U : Y.Opens) :
    Algebra R Γ(Y, U) :=
  (gY.constToPresheaf.app (op U)).hom.toAlgebra

private def originalSourceChartAlgebra (V : X.Opens) :
    Algebra R Γ(X, V) :=
  (gX.constToPresheaf.app (op V)).hom.toAlgebra

/-- The ORIGINAL geometric morphism induces an R-algebra map on the
original affine section rings. The algebra law is derived from the
commutativity of the original SCHEMES over Spec R. -/
noncomputable def originalClosedImmersionChartAlgHom (U : Y.Opens) :
    letI := originalAmbientChartAlgebra gY U
    letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
    Γ(Y, U) →ₐ[R] Γ(X, i ⁻¹ᵁ U) := by
  letI := originalAmbientChartAlgebra gY U
  letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
  have hi' : i ≫ gY =
      gX ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) := by
    simpa using hi
  have hfac := OmegaPull.fac gY gX i hi' U
  have hbase :
      gY.constToPresheaf.app (op U) ≫ i.app U =
        gX.constToPresheaf.app (op (i ⁻¹ᵁ U)) := by
    simpa using hfac.symm
  refine { toRingHom := (i.app U).hom, commutes' := ?_ }
  intro r
  have h := congrArg
    (fun f : CommRingCat.of R ⟶ Γ(X, i ⁻¹ᵁ U) => f.hom r) hbase
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h

variable [IsClosedImmersion i]

/-- The exact ORIGINAL closed-immersion affine quotient presentation.
The surjectivity proof is obtained from the closed immersion and the
genuine affine ambient open; none is supplied by a comparison interface. -/
noncomputable def originalClosedImmersionChartExtension (U : Y.Opens)
    (hU : IsAffineOpen U) :
    letI := originalAmbientChartAlgebra gY U
    letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
    Algebra.Extension R Γ(X, i ⁻¹ᵁ U) := by
  letI := originalAmbientChartAlgebra gY U
  letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
  exact Algebra.Extension.ofSurjective
    (originalClosedImmersionChartAlgHom gY gX i hi U)
    (i.app_surjective U hU)

/-- The original affine ideal kernel differential is now attached to
the TRUE scheme-theoretic chart quotient. -/
noncomputable def originalClosedImmersionChartKernelDifferential
    (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := originalAmbientChartAlgebra gY U
    letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
    let P := originalClosedImmersionChartExtension gY gX i hi U hU
    (Γ(X, i ⁻¹ᵁ U) ⊗[P.Ring] P.ker) →ₗ[
      Γ(X, i ⁻¹ᵁ U)] P.CotangentSpace := by
  letI := originalAmbientChartAlgebra gY U
  letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
  exact originalAffineKernelDifferential
    (originalClosedImmersionChartExtension gY gX i hi U hU)

/-- Normalization on EVERY original closed-immersion kernel equation.
In particular its source is the same original `i.app U` kernel as
`originalRingKernelToIdealSection`. -/
theorem originalClosedImmersionChartKernelDifferential_generator
    (U : Y.Opens) (hU : IsAffineOpen U)
    (x : letI := originalAmbientChartAlgebra gY U
      letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
      (originalClosedImmersionChartExtension gY gX i hi U hU).ker) :
    letI := originalAmbientChartAlgebra gY U
    letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
    let P := originalClosedImmersionChartExtension gY gX i hi U hU
    originalClosedImmersionChartKernelDifferential gY gX i hi U hU
      (1 ⊗ₜ[P.Ring] x) =
      (1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring]
        KaehlerDifferential.D R P.Ring x.1 := by
  letI := originalAmbientChartAlgebra gY U
  letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
  exact originalAffineKernelDifferential_one_tmul
    (originalClosedImmersionChartExtension gY gX i hi U hU) x

/-- True affine middle exactness on the ORIGINAL geometric chart, with
the actual pulled-back ring quotient and original differentials. -/
theorem originalClosedImmersionChartKernelDifferential_exact
    (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := originalAmbientChartAlgebra gY U
    letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
    let P := originalClosedImmersionChartExtension gY gX i hi U hU
    Function.Exact
      (originalClosedImmersionChartKernelDifferential gY gX i hi U hU)
      P.toKaehler := by
  letI := originalAmbientChartAlgebra gY U
  letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
  exact originalAffineKernelDifferential_exact
    (originalClosedImmersionChartExtension gY gX i hi U hU)

/-- Its original quotient Kähler projection is genuinely surjective. -/
theorem originalClosedImmersionChartProjection_surjective
    (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := originalAmbientChartAlgebra gY U
    letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
    let P := originalClosedImmersionChartExtension gY gX i hi U hU
    Function.Surjective P.toKaehler := by
  letI := originalAmbientChartAlgebra gY U
  letI := originalSourceChartAlgebra gX (i ⁻¹ᵁ U)
  exact originalAffineKaehlerProjection_surjective
    (originalClosedImmersionChartExtension gY gX i hi U hU)

end ArithCoh.Archimedean
