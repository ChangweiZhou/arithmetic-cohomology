import RequestProject.Archimedean.H1BaseChange.AffineChartTensorSections
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSections
import Mathlib.RingTheory.IsTensorProduct

/-! Actual field/base extension of coefficient sections on an affine chart.
The two ring maps are the original projections. Their pushout property is
proved from the constructed scheme chart, then the existing Mathlib
`IsPushout.cancelBaseChange` supplies tensor cancellation. No module comparison
or scalar compatibility is supplied as a premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ArithCoh.Archimedean.H1BaseChange

variable {R S : Type} [CommRing R] [CommRing S] {X : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (σ : R →+* S) (U : X.Opens)

/-- The actual pulled-back affine open is affine. -/
theorem affineChart_isAffineOpen (hU : IsAffineOpen U) :
    IsAffineOpen (affineBaseChangeChartOpen f σ U) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  exact IsAffine.of_isIso (affineBaseChangeChartTensorIso f σ U hU).hom

/-- The arithmetic action on the pulled-back chart is the composite of the
original base scalar map and the original second-projection scalar map. -/
def affineChartSectionBaseAlgebra :
    Algebra R Γ(pullback f (Spec.map (CommRingCat.ofHom σ)),
      affineBaseChangeChartOpen f σ U) := by
  letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
    (affineBaseChangeChartOpen f σ U)
  exact ((algebraMap S _).comp σ).toAlgebra

/-- Scalar compatibility follows from the two proved tensor-inclusion formulas. -/
theorem affineChartSection_scalarTower (hU : IsAffineOpen U) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
      (affineBaseChangeChartOpen f σ U)
    letI := affineChartSectionBaseAlgebra f σ U
    letI : Algebra (Γ(X, U) : CommRingCat)
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) :=
    ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).app U).hom.toAlgebra
    IsScalarTower R (Γ(X, U) : CommRingCat)
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
    (affineBaseChangeChartOpen f σ U)
  letI := affineChartSectionBaseAlgebra f σ U
  letI : Algebra (Γ(X, U) : CommRingCat)
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) :=
    ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).app U).hom.toAlgebra
  letI : IsScalarTower R S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply IsScalarTower.of_algebraMap_eq
  intro r
  let e := affineChartTensorSectionAlgEquiv f σ U hU
  calc
    algebraMap R _ r = e (algebraMap R (S ⊗[R] (Γ(X, U) : CommRingCat)) r) :=
      ((e.restrictScalars R).commutes r).symm
    _ = e ((1 : S) ⊗ₜ[R] algebraMap R (Γ(X, U) : CommRingCat) r) := by
      rw [Algebra.TensorProduct.algebraMap_apply']
    _ = algebraMap (Γ(X, U) : CommRingCat) _ (algebraMap R (Γ(X, U) : CommRingCat) r) :=
      affineChartTensorSectionRingEquiv_includeRight f σ U hU _

/-- The actual square of chart section rings is a pushout. -/
theorem affineChartSection_isPushout (hU : IsAffineOpen U) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
      (affineBaseChangeChartOpen f σ U)
    letI := affineChartSectionBaseAlgebra f σ U
    letI : Algebra (Γ(X, U) : CommRingCat)
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) :=
    ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).app U).hom.toAlgebra
    letI := affineChartSection_scalarTower f σ U hU
    letI : IsScalarTower R S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Algebra.IsPushout R S (Γ(X, U) : CommRingCat)
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
    (affineBaseChangeChartOpen f σ U)
  letI := affineChartSectionBaseAlgebra f σ U
  letI : Algebra (Γ(X, U) : CommRingCat)
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) :=
    ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).app U).hom.toAlgebra
  letI := affineChartSection_scalarTower f σ U hU
  letI : IsScalarTower R S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := S) (B := (Γ(X, U) : CommRingCat))
  apply Algebra.IsPushout.of_equiv (affineChartTensorSectionAlgEquiv f σ U hU)
  ext a
  exact affineChartTensorSectionRingEquiv_includeRight f σ U hU a

/-- The genuine field/base tensor comparison on an actual affine open.
Quasicoherence is required only for the original affine restriction. -/
def affineChartTensorModuleEquiv (hU : IsAffineOpen U) (N : X.Modules)
    [(N.restrict hU.fromSpec).IsQuasicoherent] :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    letI : Module R Γ(N, U) := Module.compHom _ (algebraMap R (Γ(X, U) : CommRingCat))
    letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
      (affineBaseChangeChartOpen f σ U)
    letI : Module S
        Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
          affineBaseChangeChartOpen f σ U) :=
      Module.compHom _ (algebraMap S
        Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U))
    S ⊗[R] Γ(N, U) ≃ₗ[S]
      Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
        affineBaseChangeChartOpen f σ U) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  letI : Module R Γ(N, U) := Module.compHom _ (algebraMap R (Γ(X, U) : CommRingCat))
  letI : IsScalarTower R (Γ(X, U) : CommRingCat) Γ(N, U) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
    (affineBaseChangeChartOpen f σ U)
  letI := affineChartSectionBaseAlgebra f σ U
  letI : Algebra (Γ(X, U) : CommRingCat)
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) :=
    ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).app U).hom.toAlgebra
  letI := affineChartSection_scalarTower f σ U hU
  letI : IsScalarTower R S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := affineChartSection_isPushout f σ U hU
  letI : Module S
      Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
        affineBaseChangeChartOpen f σ U) :=
    Module.compHom _ (algebraMap S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U))
  letI : IsScalarTower S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U)
      Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
        affineBaseChangeChartOpen f σ U) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e :
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U)
        ⊗[(Γ(X, U) : CommRingCat)] Γ(N, U) ≃ₗ[
          Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U)]
      Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
        affineBaseChangeChartOpen f σ U) :=
    (affineOpenPullbackSectionsIso
      (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) N U hU
      (affineChart_isAffineOpen f σ U hU)).toLinearEquiv
  exact (Algebra.IsPushout.cancelBaseChange R S (Γ(X, U) : CommRingCat)
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), affineBaseChangeChartOpen f σ U)
      Γ(N, U)).symm ≪≫ₗ e.restrictScalars S

end ArithCoh.Archimedean.H1BaseChange
