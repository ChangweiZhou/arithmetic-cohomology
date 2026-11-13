import RequestProject.Archimedean.ComplexFibreChartIdealExtension

/-! Literal generator normalization for the actual ideal extension. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.Archimedean.ComplexFibreChartIdealExtension

/-- Equality transport between scalar extensions preserves the tensor unit. -/
theorem eqToIso_extendScalars_one_tmul {R S : Type} [CommRing R] [CommRing S]
    (f g : R →+* S) (h : f = g) (M : ModuleCat R) (m : M) :
    (eqToIso (congrArg (fun a => (ModuleCat.extendScalars a).obj M) h)).hom
      ((1 : S) ⊗ₜ[R,f] m) = (1 : S) ⊗ₜ[R,g] m := by
  subst g
  rfl

/-- Scalar-extension composition, normalized before instantiation on the
large actual chart carriers. -/
theorem compositeExtension_one_tmul {R T S : Type}
    [CommRing R] [CommRing T] [CommRing S]
    (a : R →+* S) (t : R →+* T) (e : T ≃+* S)
    (h : a = e.toRingHom.comp t) (M : ModuleCat R)
    (J : ModuleCat T) (N : ModuleCat S)
    (k : (ModuleCat.extendScalars t).obj M ≅ J)
    (f : J →ₛₗ[e.toRingHom] N) (hf : Function.Bijective f) (m : M) :
    ((eqToIso (congrArg (fun b => (ModuleCat.extendScalars b).obj M) h) ≪≫
      (ModuleCat.extendScalarsComp t e.toRingHom).app M ≪≫
      (ModuleCat.extendScalars e.toRingHom).mapIso k ≪≫
      extensionAlongEquiv e J N f hf).hom) ((1 : S) ⊗ₜ[R,a] m) =
        f (k.hom ((1 : T) ⊗ₜ[R,t] m)) := by
  simp only [Iso.trans_hom, CategoryTheory.comp_apply, Functor.mapIso_hom, Iso.app_hom]
  rw [eqToIso_extendScalars_one_tmul, ModuleCat.extendScalarsComp_hom_app_one_tmul]
  erw [ModuleCat.ExtendScalars.map_tmul]
  exact extensionAlongEquiv_one_tmul e J N f hf _
  all_goals assumption

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

/-- On every original ideal generator the comparison is its literal pullback
under the original ambient projection. No frame or scalar is chosen. -/
theorem idealExtensionIso_one_tmul
    (z : ComplexFibreChartIdealBaseChange.originalIdeal C i) :
    ((idealExtensionIso C σ i).hom
      ((1 : Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i))
        ⊗ₜ[ComplexFibreChartIdealBaseChange.Ambient C i,ambientProjection C σ i] z)).1 =
      ambientProjection C σ i z.1 := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (standardChartScalar (𝓞 K) C.dimension i).toAlgebra
  let T := ℂ ⊗[𝓞 K] ComplexFibreChartIdealBaseChange.Ambient C i
  let e := complexProjectiveAmbientChartSectionRingEquiv C σ i
  haveI := RingHomInvPair.of_ringEquiv e
  haveI := RingHomInvPair.symm
    (e : T →+* Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i))
    (e.symm : Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) →+* T)
  let t : ComplexFibreChartIdealBaseChange.Ambient C i →+* T :=
    Algebra.TensorProduct.includeRight.toRingHom
  have ha : ambientProjection C σ i = e.toRingHom.comp t := ambientProjection_factor C σ i
  have hn := compositeExtension_one_tmul
    (R := ComplexFibreChartIdealBaseChange.Ambient C i) (T := T)
    (S := Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i))
    (ambientProjection C σ i) t e ha
    (ModuleCat.of (ComplexFibreChartIdealBaseChange.Ambient C i)
      (ComplexFibreChartIdealBaseChange.originalIdeal C i))
    (ModuleCat.of T (ComplexFibreChartIdealBaseChange.tensorIdeal C σ i))
    (ModuleCat.of Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i)
      (ComplexFibreActualChartIdeal.actualIdeal C σ i))
    (ComplexFibreChartIdealBaseChange.idealEquiv C σ i).toModuleIso
    (ComplexFibreActualChartIdeal.kernelEquiv C σ i).toLinearMap
    (ComplexFibreActualChartIdeal.kernelEquiv C σ i).bijective z
  exact (congrArg Subtype.val hn).trans
    (ComplexFibreActualChartIdeal.original_generator C σ i z)

end ArithCoh.Archimedean.ComplexFibreChartIdealExtension
