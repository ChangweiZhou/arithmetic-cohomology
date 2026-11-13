import RequestProject.Archimedean.ThetaFamily.GraphSliceKernel
import RequestProject.Archimedean.ThetaFamily.OriginalSpecIdealPullbackComparison

/-! The actual-Spec graph-ideal comparison on the literal parameter slice.
Both the scalar-extension isomorphism and its inclusion law are constructed
by the graph specialization, so this receiver takes no comparison input. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.GraphSlice

variable {A R : Type} [CommRing A] [CommRing R]
  [Algebra ℂ A] [Algebra ℂ R]
  (g : A →ₐ[ℂ] R) (b : R →ₐ[ℂ] ℂ)

private theorem pointEvaluation_surjective : Function.Surjective (pointEvaluation g b) := by
  intro c
  refine ⟨algebraMap ℂ A c, ?_⟩
  exact ((pointEvaluation g b).commutes c).trans (Algebra.algebraMap_self_apply (R := ℂ) c)

private instance graphSpecClosed : IsClosedImmersion
    (Spec.map (CommRingCat.ofHom (graphQuotient g).toRingHom)) :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (graphQuotient g).toRingHom) (graphQuotient_surjective g)

private instance graphPointSpecClosed : IsClosedImmersion
    (Spec.map (CommRingCat.ofHom (pointEvaluation g b).toRingHom)) :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (pointEvaluation g b).toRingHom) (pointEvaluation_surjective g b)

/-- The literal graph ideal pulls back along its parameter specialization
to the literal evaluation-point ideal. -/
def graphSliceIdealPullbackIso :
    (Scheme.Modules.pullback (Spec.map
      (CommRingCat.ofHom (graphSlice (A := A) b).toRingHom))).obj
      ((Spec.map (CommRingCat.ofHom (graphQuotient g).toRingHom)).ker.toModules) ≅
    (Spec.map (CommRingCat.ofHom (pointEvaluation g b).toRingHom)).ker.toModules :=
  originalSpecClosedIdealPullbackIso
    (CommRingCat.ofHom (graphQuotient g).toRingHom)
    (CommRingCat.ofHom (graphSlice (A := A) b).toRingHom)
    (CommRingCat.ofHom (pointEvaluation g b).toRingHom)
    (graphSliceIdealIso g b)

/-- The original inclusions and pullback-unit normalization are retained. -/
theorem graphSliceIdealPullbackIso_inclusion :
    (graphSliceIdealPullbackIso g b).hom ≫
      (Spec.map (CommRingCat.ofHom (pointEvaluation g b).toRingHom)).ker.toModulesι =
    (Scheme.Modules.pullback (Spec.map
      (CommRingCat.ofHom (graphSlice (A := A) b).toRingHom))).map
      (Spec.map (CommRingCat.ofHom (graphQuotient g).toRingHom)).ker.toModulesι ≫
      (pullbackUnitIso (Spec.map
        (CommRingCat.ofHom (graphSlice (A := A) b).toRingHom))).hom :=
  originalSpecClosedIdealPullbackIso_inclusion
    (CommRingCat.ofHom (graphQuotient g).toRingHom)
    (CommRingCat.ofHom (graphSlice (A := A) b).toRingHom)
    (CommRingCat.ofHom (pointEvaluation g b).toRingHom)
    (graphSliceIdealIso g b) (graphSliceIdealIso_one_tmul g b)

end ArithCoh.Archimedean.ThetaFamily.GraphSlice
