import RequestProject.Archimedean.ComplexFibreActualChartIdeal
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Canonical extension of the actual original chart ideal. The map is the
normalized tensor-kernel comparison followed by the actual ambient chart
ring equivalence, with scalar extension performed along the original
ambient projection. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.Archimedean.ComplexFibreChartIdealExtension

/-- Extend a bijective semilinear map along its actual ring equivalence.
The counit fixes the map on every tensor generator. -/
def extensionAlongEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (M : ModuleCat R) (N : ModuleCat S)
    (f : M →ₛₗ[e.toRingHom] N) (hf : Function.Bijective f) :
    (ModuleCat.extendScalars e.toRingHom).obj M ≅ N := by
  let g := ModuleCat.semilinearMapAddEquiv e.toRingHom M N f
  let j : M ≅ (ModuleCat.restrictScalars e.toRingHom).obj N :=
    (LinearEquiv.ofBijective g.hom hf).toModuleIso
  exact (ModuleCat.extendScalars e.toRingHom).mapIso j ≪≫
    asIso ((ModuleCat.extendRestrictScalarsAdj e.toRingHom).counit.app N)

theorem extensionAlongEquiv_one_tmul {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (M : ModuleCat R) (N : ModuleCat S)
    (f : M →ₛₗ[e.toRingHom] N) (hf : Function.Bijective f) (m : M) :
    (extensionAlongEquiv e M N f hf).hom ((1 : S) ⊗ₜ[R,e.toRingHom] m) = f m := by
  change (ModuleCat.ExtendRestrictScalarsAdj.Counit.map e.toRingHom)
    ((ModuleCat.extendScalars e.toRingHom).map
      (LinearEquiv.ofBijective
        (ModuleCat.semilinearMapAddEquiv e.toRingHom M N f).hom hf).toModuleIso.hom
      ((1 : S) ⊗ₜ[R,e.toRingHom] m)) = f m
  rw [ModuleCat.ExtendScalars.map_tmul]
  erw [ModuleCat.ExtendRestrictScalarsAdj.Counit.map_hom_apply]
  simp only [TensorProduct.lift.tmul]
  exact one_smul S (f m)

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance arithmeticAmbientAlgebra :
    Algebra (𝓞 K) (ComplexFibreChartIdealBaseChange.Ambient C i) :=
  (standardChartScalar (𝓞 K) C.dimension i).toAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra

abbrev ambientProjection :
    ComplexFibreChartIdealBaseChange.Ambient C i →+*
      Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  ((complexProjectiveAmbientProjection C σ).app
    (standardOpen (𝓞 K) C.dimension i)).hom

/-- The scalar map in the comparison is the original ambient projection. -/
theorem ambientProjection_factor :
    letI := complexFibreChartComplexAlgebra σ
    ambientProjection C σ i =
      (complexProjectiveAmbientChartSectionRingEquiv C σ i).toRingHom.comp
        (Algebra.TensorProduct.includeRight :
          ComplexFibreChartIdealBaseChange.Ambient C i →ₐ[𝓞 K]
            ℂ ⊗[𝓞 K] ComplexFibreChartIdealBaseChange.Ambient C i).toRingHom := by
  letI := complexFibreChartComplexAlgebra σ
  ext z
  exact (complexProjectiveAmbientChartSectionRingEquiv_includeRight C σ i z).symm

/-- The original ideal, extended along the original ambient projection,
identifies canonically with the actual complex-embedding chart ideal. -/
def idealExtensionIso :
    (ModuleCat.extendScalars (ambientProjection C σ i)).obj
      (ModuleCat.of (ComplexFibreChartIdealBaseChange.Ambient C i)
        (ComplexFibreChartIdealBaseChange.originalIdeal C i)) ≅
      ModuleCat.of
        Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i)
        (ComplexFibreActualChartIdeal.actualIdeal C σ i) := by
  letI := complexFibreChartComplexAlgebra σ
  let T := ℂ ⊗[𝓞 K] ComplexFibreChartIdealBaseChange.Ambient C i
  let t : ComplexFibreChartIdealBaseChange.Ambient C i →+* T :=
    Algebra.TensorProduct.includeRight.toRingHom
  let e := complexProjectiveAmbientChartSectionRingEquiv C σ i
  haveI := RingHomInvPair.of_ringEquiv e
  haveI := RingHomInvPair.symm
    (e : T →+* Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i))
    (e.symm : Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) →+* T)
  let M := ModuleCat.of (ComplexFibreChartIdealBaseChange.Ambient C i)
    (ComplexFibreChartIdealBaseChange.originalIdeal C i)
  let J := ModuleCat.of T (ComplexFibreChartIdealBaseChange.tensorIdeal C σ i)
  let N := ModuleCat.of
    Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i)
    (ComplexFibreActualChartIdeal.actualIdeal C σ i)
  let k : (ModuleCat.extendScalars t).obj M ≅ J :=
    (ComplexFibreChartIdealBaseChange.idealEquiv C σ i).toModuleIso
  exact eqToIso (congrArg (fun a => (ModuleCat.extendScalars a).obj M)
      (ambientProjection_factor C σ i)) ≪≫
    (ModuleCat.extendScalarsComp t e.toRingHom).app M ≪≫
    (ModuleCat.extendScalars e.toRingHom).mapIso k ≪≫
    extensionAlongEquiv e J N
      (ComplexFibreActualChartIdeal.kernelEquiv C σ i).toLinearMap
      (ComplexFibreActualChartIdeal.kernelEquiv C σ i).bijective

end ArithCoh.Archimedean.ComplexFibreChartIdealExtension
