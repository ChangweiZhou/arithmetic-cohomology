import RequestProject.Archimedean.ComplexFibreConormalChartComparison
import RequestProject.Archimedean.ComplexFibreChartIdealExtensionNormalization

/-! The actual conormal module comparison preserves every original unit
tensor generator. The actual ideal term is fixed by its literal ambient
inclusion, as proved in ComplexFibreChartIdealExtensionNormalization. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TensorProduct
open ArithCoh.Curves ArithCoh.Projective
open scoped ChangeOfRings

namespace ArithCoh.Archimedean.ComplexFibreConormalChartComparison

/-- Inverse scalar-extension associativity preserves the tensor units. -/
theorem extendScalarsComp_inv_one_tmul {A B D : Type}
    [CommRing A] [CommRing B] [CommRing D]
    (q : A →+* B) (b : B →+* D) (M : ModuleCat A) (m : M) :
    (ModuleCat.extendScalarsComp q b).inv.app M
      ((1 : D) ⊗ₜ[B,b] ((1 : B) ⊗ₜ[A,q] m)) =
        (1 : D) ⊗ₜ[A,b.comp q] m := by
  rw [← ModuleCat.extendScalarsComp_hom_app_one_tmul q b M m]
  change ((ModuleCat.extendScalarsComp q b).hom.app M ≫
    (ModuleCat.extendScalarsComp q b).inv.app M) ((1 : D) ⊗ₜ[A,b.comp q] m) = _
  rw [Iso.hom_inv_id_app]
  rfl

/-- The actual commuting square's scalar-extension comparison is normalized
on original generators; this is proved before the geometric specialization. -/
theorem conormalSquare_one_tmul {A B A' B' : Type}
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (q : A →+* B) (b : B →+* B') (a : A →+* A') (q' : A' →+* B')
    (h : b.comp q = q'.comp a) (M : ModuleCat A) (N : ModuleCat A')
    (k : (ModuleCat.extendScalars a).obj M ≅ N) (m : M) :
    (((ModuleCat.extendScalarsComp q b).symm.app M ≪≫
      eqToIso (congrArg (fun f => (ModuleCat.extendScalars f).obj M) h) ≪≫
      (ModuleCat.extendScalarsComp a q').app M ≪≫
      (ModuleCat.extendScalars q').mapIso k).hom)
        ((1 : B') ⊗ₜ[B,b] ((1 : B) ⊗ₜ[A,q] m)) =
      (1 : B') ⊗ₜ[A',q'] (k.hom ((1 : A') ⊗ₜ[A,a] m)) := by
  simp only [Iso.trans_hom, CategoryTheory.comp_apply, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom]
  rw [extendScalarsComp_inv_one_tmul q b M m,
    ComplexFibreChartIdealExtension.eqToIso_extendScalars_one_tmul,
    ModuleCat.extendScalarsComp_hom_app_one_tmul]
  erw [ModuleCat.ExtendScalars.map_tmul]
  all_goals assumption

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

/-- The actual conormal comparison carries each original generator to the
canonical extension of that same generator. There is no free scalar. -/
theorem conormalModuleIso_one_tmul
    (z : ComplexFibreChartIdealBaseChange.originalIdeal C i) :
    (conormalModuleIso C σ i).hom
      ((1 : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i))
        ⊗ₜ[ComplexFibreChartIdealBaseChange.Curve C i,curveProjection C σ i]
        ((1 : ComplexFibreChartIdealBaseChange.Curve C i)
          ⊗ₜ[ComplexFibreChartIdealBaseChange.Ambient C i,originalQuotient C i] z)) =
      (1 : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i))
        ⊗ₜ[Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i),actualQuotient C σ i]
        ((ComplexFibreChartIdealExtension.idealExtensionIso C σ i).hom
          ((1 : Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i))
            ⊗ₜ[ComplexFibreChartIdealBaseChange.Ambient C i,
              ComplexFibreChartIdealExtension.ambientProjection C σ i] z)) :=
  conormalSquare_one_tmul (originalQuotient C i) (curveProjection C σ i)
    (ComplexFibreChartIdealExtension.ambientProjection C σ i) (actualQuotient C σ i)
    (complexFibreEmbeddingChartRingSquare C σ i) (originalIdealModule C i)
    (actualIdealModule C σ i) (ComplexFibreChartIdealExtension.idealExtensionIso C σ i) z

end ArithCoh.Archimedean.ComplexFibreConormalChartComparison
