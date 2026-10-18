import RequestProject.Archimedean.H1BaseChange.AffineChartTensorModule
import RequestProject.Archimedean.H1BaseChange.RingHomBasePushoutComparison
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ArithCoh.Archimedean.H1BaseChange
variable {R S : Type} [CommRing R] [CommRing S] {X : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (σ : R →+* S) (N : X.Modules)

/-- The original coefficient map is the ring-hom-first comparison, with the same ModuleCat iso. -/
theorem affineChartTensorModuleEquiv_eq_ringHomBase (U : X.Opens) (hU : IsAffineOpen U)
    [(N.restrict hU.fromSpec).IsQuasicoherent] :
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
  affineChartTensorModuleEquiv f σ U hU N =
    ringHomBasePushoutComparison σ
      ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).app U)
      Γ(N, U)
      Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
        (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U)
      (affineOpenPullbackSectionsIso
        (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) N U hU
        (affineChart_isAffineOpen f σ U hU)) := by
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
  rfl

end ArithCoh.Archimedean.H1BaseChange
