import RequestProject.Archimedean.H1BaseChange.AffineChartTensorModule
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnit
import RequestProject.Archimedean.H1BaseChange.BaseLinearSectionRestriction
import RequestProject.Archimedean.H1BaseChange.AffineChartModuleBaseProjection
import RequestProject.Archimedean.H1BaseChange.RingHomBaseUnitSubstitution

/-! Normalization and restriction of the actual coefficient-module tensor
comparison. The original pullback adjunction unit fixes the map on generators;
its naturality then proves restriction on all coefficient tensors. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct
namespace ArithCoh.Archimedean.H1BaseChange
variable {R S : Type} [CommRing R] [CommRing S] {X : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (σ : R →+* S) (N : X.Modules)

/-- Tensoring an original section with one gives the literal pullback-unit section. -/
theorem affineChartTensorModuleEquiv_one_tmul (U : X.Opens) (hU : IsAffineOpen U)
    [(N.restrict hU.fromSpec).IsQuasicoherent] (s : Γ(N, U)) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    letI : Module R Γ(N, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
      (affineBaseChangeChartOpen f σ U)
    letI : Module S
        Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
          affineBaseChangeChartOpen f σ U) :=
      Module.compHom _ (algebraMap S
        Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U))
    affineChartTensorModuleEquiv f σ U hU N ((1 : S) ⊗ₜ[R] s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).unit.app N).app U s) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  letI : Module R Γ(N, U) := Module.compHom _ (algebraMap R (Γ(X, U) : CommRingCat))
  letI : IsScalarTower R (Γ(X, U) : CommRingCat) Γ(N, U) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
    (((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U))
  letI : Algebra R (Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U) : CommRingCat) := affineChartSectionBaseAlgebra f σ U
  letI : Algebra (Γ(X, U) : CommRingCat)
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U)) :=
    ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).app U).hom.toAlgebra
  letI : IsScalarTower R (Γ(X, U) : CommRingCat) (Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U) : CommRingCat) :=
    affineChartSection_scalarTower f σ U hU
  letI : IsScalarTower R S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra.IsPushout R S (Γ(X, U) : CommRingCat) (Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U) : CommRingCat) :=
    affineChartSection_isPushout f σ U hU
  letI : Module S
      Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
        ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U)) :=
    Module.compHom _ (algebraMap S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U)))
  letI : IsScalarTower S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U))
      Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
        ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact ringHomBasePushoutComparison_unit_of_eq σ
    ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).app U)
    Γ(N, U)
    Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
      (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U)
    (affineOpenPullbackSectionsIso
      (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) N U hU
      (affineChart_isAffineOpen f σ U hU))
    (affineChartTensorModuleEquiv f σ U hU N)
    (affineChartTensorModuleEquiv_eq_ringHomBase f σ N U hU) s
    ((((Scheme.Modules.pullbackPushforwardAdjunction
      (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).unit.app N).app U) s)
    (affineOpenPullbackSectionsIso_one_tmul
      (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) N U hU
      (affineChart_isAffineOpen f σ U hU) s)

end ArithCoh.Archimedean.H1BaseChange
