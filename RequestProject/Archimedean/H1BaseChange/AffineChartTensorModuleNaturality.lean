import RequestProject.Archimedean.H1BaseChange.AffineChartTensorModuleUnit
import RequestProject.Archimedean.H1BaseChange.BaseLinearSectionRestriction

/-! Restriction compatibility of the actual coefficient-module tensor comparison.
The literal pullback adjunction unit fixes its value on pure tensors. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct
namespace ArithCoh.Archimedean.H1BaseChange
variable {R S : Type} [CommRing R] [CommRing S] {X : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (σ : R →+* S) (N : X.Modules)

/-- Pure coefficient tensors use the original second-projection scalar action. -/
theorem affineChartTensorModuleEquiv_tmul (U : X.Opens) (hU : IsAffineOpen U)
    [(N.restrict hU.fromSpec).IsQuasicoherent] (a : S) (s : Γ(N, U)) :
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
    affineChartTensorModuleEquiv f σ U hU N (a ⊗ₜ[R] s) =
      a • (show Γ((Scheme.Modules.pullback
        (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
          affineBaseChangeChartOpen f σ U) from
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).unit.app N).app U s)) := by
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
  have ht : a ⊗ₜ[R] s = a • ((1 : S) ⊗ₜ[R] s) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul, affineChartTensorModuleEquiv_one_tmul]

/-- The full coefficient-module restriction square for actual affine base
change, on every tensor. Both sides use literal presheaf restriction maps. -/
theorem affineChartTensorModuleEquiv_restrict {V U : X.Opens}
    (hVU : V ≤ U) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    [(N.restrict hU.fromSpec).IsQuasicoherent]
    [(N.restrict hV.fromSpec).IsQuasicoherent] :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    letI : Module R Γ(N, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module R Γ(N, V) := Module.compHom _ (algebraMap R Γ(X, V))
    letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
      ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U)
    letI : Module S
        Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
          (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U) :=
      Module.compHom _ (algebraMap S
        Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U))
    letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
      ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ V)
    letI : Module S
        Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
          (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ V) :=
      Module.compHom _ (algebraMap S
        Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ V))
    ∀ t : S ⊗[R] Γ(N, U),
      baseLinearSectionRestriction
          (pullback.snd f (Spec.map (CommRingCat.ofHom σ)))
          ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N)
          ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))).preimage_mono hVU)
        (affineChartTensorModuleEquiv f σ U hU N t) =
      affineChartTensorModuleEquiv f σ V hV N
        ((baseLinearSectionRestriction f N hVU).lTensor S t) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra V
  letI : Module R Γ(N, U) := Module.compHom _ (algebraMap R Γ(X, U))
  letI : Module R Γ(N, V) := Module.compHom _ (algebraMap R Γ(X, V))
  letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
    ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U)
  letI : Module S
      Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
        (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U) :=
    Module.compHom _ (algebraMap S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ U))
  letI := (pullback.snd f (Spec.map (CommRingCat.ofHom σ))).sectionsAlgebra
    ((pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ V)
  letI : Module S
      Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).obj N,
        (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ V) :=
    Module.compHom _ (algebraMap S
      Γ(pullback f (Spec.map (CommRingCat.ofHom σ)), (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) ⁻¹ᵁ V))
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
      rw [affineChartTensorModuleEquiv_tmul, map_smul, LinearMap.lTensor_tmul,
        affineChartTensorModuleEquiv_tmul]
      congr 1
      rw [baseLinearSectionRestriction_apply, baseLinearSectionRestriction_apply]
      exact (congrArg (fun q => q s)
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (pullback.fst f (Spec.map (CommRingCat.ofHom σ)))).unit.app N).mapPresheaf.naturality
          (homOfLE hVU).op)).symm

end ArithCoh.Archimedean.H1BaseChange
