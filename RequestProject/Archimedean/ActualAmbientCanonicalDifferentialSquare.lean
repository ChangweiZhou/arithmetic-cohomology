import RequestProject.Archimedean.ActualAmbientCanonicalSectionNormalization
import RequestProject.Archimedean.ComplexOriginalTopDifferentialGenerator

/-!
# The actual original ambient canonical differential square

The canonical bridge is constructed from original sheafification and geometric
pullback adjunctions. Its compatibility with the actual determinant receiver
is proved on the genuine signed original differential generator and extended
to the entire sheaf by the checked rank-one generation theorem.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreAmbientCanonicalFactor
open ArithCoh.Archimedean.ComplexFibreAmbientCanonicalNormalization
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Archimedean.ComplexRefinedAmbientScalarMap
open ArithCoh.Archimedean.ComplexRefinedAmbientTopComparison
open ArithCoh.Archimedean.ActualAmbientCanonicalSectionBridge
open ArithCoh.Archimedean.ActualAmbientCanonicalSectionNormalization
open ArithCoh.Archimedean.ComplexOriginalTopDifferentialGenerator
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ActualAmbientCanonicalDifferentialSquare

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)
variable [IsOpenImmersion (Spec.map f)]

/-- The full actual ambient square. No compatibility or normalization premise
is supplied: β is the genuine original top-differential section adjoint. -/
theorem actualAmbientCanonicalBridge_differential_square :
    actualAmbientCanonicalBridge C σ i f ≫ (ambientFactorIso C σ i f).hom =
      (tilde.functor T).map (actualTopDifferentialComparison C σ i f) := by
  apply actualOriginalTopDifferential_tilde_hom_ext C i σ f
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hw : actualSignedOriginalTopDifferentialGenerator C i σ f =
      (1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (actualOriginalChartScalarMap C σ i f).hom]
          originalSignedTopDifferential C i := rfl
  rw [hw]
  rw [actualAmbientCanonicalBridge_signed_generator,
    ambientFactorIso_generator_originalDifferentials]
  exact (congrArg
    (fun q => q (actualSignedOriginalTopDifferentialGenerator C i σ f))
    (tilde.toOpen_map_app (actualTopDifferentialComparison C σ i f) ⊤)).symm

end ArithCoh.Archimedean.ActualAmbientCanonicalDifferentialSquare
