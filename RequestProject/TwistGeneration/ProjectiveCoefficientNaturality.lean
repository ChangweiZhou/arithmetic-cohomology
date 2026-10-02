module

public import RequestProject.TwistGeneration.ProjectiveCoefficientCohomology

/-! Naturality in the genuinely projective coefficient module. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct
open ArithCoh.Curves ArithCoh.SheafCoh

namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤))
  (F : X.Modules) {P Q : Type} [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

/-- A linear map of coefficients acts on the actual section Hom modules by dual precomposition. -/
def projectiveCoefficientMap (f : P →ₗ[R] Q) :
    projectiveCoefficient φ F P ⟶ projectiveCoefficient φ F Q :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun s =>
            ⟨s.1.comp f.dualMap.toAddMonoidHom, fun r l => by
              change s.1 (f.dualMap (r • l)) = _
              rw [map_smul]
              exact s.2 r (f.dualMap l)⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := fun _ _ _ => by ext s; rfl }
    (fun _ _ _ => rfl)⟩

@[simp] theorem projectiveCoefficientMap_app (f : P →ₗ[R] Q) (W : X.Opens)
    (s : Γ(projectiveCoefficient φ F P, W)) (l : Module.Dual R Q) :
    ((projectiveCoefficientMap φ F f).app W s).1 l = s.1 (l.comp f) := rfl

/-- Evaluation after a coefficient map is evaluation against the pulled-back functional. -/
@[reassoc (attr := simp)] theorem projectiveCoefficientMap_eval (f : P →ₗ[R] Q)
    (l : Module.Dual R Q) :
    projectiveCoefficientMap φ F f ≫ projectiveCoefficientEval φ F Q l =
      projectiveCoefficientEval φ F P (l.comp f) := by
  apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
  apply Sheaf.hom_ext
  ext W s
  rfl

/-- Tensor-Hom evaluation commutes with an arbitrary linear map of coefficients. -/
theorem coefficientTensorHom_naturality {H : Type} [AddCommGroup H] [Module R H]
    (f : P →ₗ[R] Q) (t : P ⊗[R] H) (l : Module.Dual R Q) :
    tensorToHomDual R Q H ((TensorProduct.comm R Q H) (f.rTensor H t)) l =
      tensorToHomDual R P H ((TensorProduct.comm R P H) t) (l.comp f) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p h => rfl
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

variable [Module.Finite R P] [Module.Projective R P]
  [Module.Finite R Q] [Module.Projective R Q]

/-- The all-degree `R`-linear comparison is natural in every map `P →ₗ[R] Q`.
No basis, constant-rank, or freeness condition is imposed on either module. -/
theorem projectiveCoefficientCohomology_naturality (f : P →ₗ[R] Q)
    (q : ℕ) (W : X.Opens)
    (x : RH (baseAction φ (projectiveCoefficient φ F P)) q W) :
    projectiveCoefficientCohomology φ F Q q W
      (cohomologyLinearMapOn φ (projectiveCoefficientMap φ F f) q W x) =
        f.rTensor (RH (baseAction φ F) q W)
          (projectiveCoefficientCohomology φ F P q W x) := by
  apply (TensorProduct.comm R Q _).injective
  apply (homDualTensorEquiv R Q _).injective
  ext l
  change tensorToHomDual R Q _ ((TensorProduct.comm R Q _) _) l =
    tensorToHomDual R Q _ ((TensorProduct.comm R Q _) _) l
  rw [projectiveCoefficientCohomology_spec, coefficientTensorHom_naturality,
    projectiveCoefficientCohomology_spec]
  change H'map ((moduleSheafToAb X).map (projectiveCoefficientEval φ F Q l)) q W
    (H'map ((moduleSheafToAb X).map (projectiveCoefficientMap φ F f)) q W x) =
      H'map ((moduleSheafToAb X).map (projectiveCoefficientEval φ F P (l.comp f))) q W x
  rw [← H'map_comp, ← Functor.map_comp, projectiveCoefficientMap_eval]

end ArithCoh.TwistGeneration
