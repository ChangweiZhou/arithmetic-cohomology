module

public import RequestProject.TwistGeneration.ProjectiveCoefficientSheaf
public import RequestProject.TwistGeneration.KernelLinearSequences

/-! All-degree base-linear cohomology of actual finite-projective coefficient sheaves. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct
open ArithCoh.Curves ArithCoh.SheafCoh

namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤))
  (F : X.Modules) (P : Type) [AddCommGroup P] [Module R P]
  [Module.Finite R P] [Module.Projective R P]

/-- The raw Hom target of the genuine finite-projective cohomology comparison. -/
def coefficientHomRHEquiv (q : ℕ) (W : X.Opens) :
    homRH (baseAction φ F) (Module.Dual R P) q W ≃+
      (Module.Dual R P →ₗ[R] RH (baseAction φ F) q W) where
  toFun s := { toFun := s.1, map_add' := map_add s.1, map_smul' := s.2 }
  invFun s := ⟨s.toAddMonoidHom, s.map_smul⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Additive cohomology comparison, obtained from the proved finite-retract theorem. -/
def projectiveCoefficientCohomologyHomAddEquiv (q : ℕ) (W : X.Opens) :
    RH (baseAction φ (projectiveCoefficient φ F P)) q W ≃+
      (Module.Dual R P →ₗ[R] RH (baseAction φ F) q W) :=
  (coeffH'Equiv (baseAction φ F) (Module.Dual R P) q W).trans
    (coefficientHomRHEquiv φ F P q W)

/-- Its evaluation is exactly the induced cohomology map of the actual evaluation morphism. -/
@[simp] theorem projectiveCoefficientCohomologyHomAddEquiv_apply (q : ℕ) (W : X.Opens)
    (x : RH (baseAction φ (projectiveCoefficient φ F P)) q W) (l : Module.Dual R P) :
    projectiveCoefficientCohomologyHomAddEquiv φ F P q W x l =
      cohomologyLinearMapOn φ (projectiveCoefficientEval φ F P l) q W x := rfl

/-- All-degree comparison as a genuinely base-linear equivalence. -/
def projectiveCoefficientCohomologyHomEquiv (q : ℕ) (W : X.Opens) :
    RH (baseAction φ (projectiveCoefficient φ F P)) q W ≃ₗ[R]
      (Module.Dual R P →ₗ[R] RH (baseAction φ F) q W) :=
  { projectiveCoefficientCohomologyHomAddEquiv φ F P q W with
    map_smul' := fun r x => by
      ext l
      exact (cohomologyLinearMapOn φ (projectiveCoefficientEval φ F P l) q W).map_smul r x }

/-- `H^q(W,P ⊗_R F) ≃ₗ[R] P ⊗_R H^q(W,F)`, for genuinely finite projective `P`.
The underlying cohomology is Mathlib's `Sheaf.H'` and the action is canonical. -/
def projectiveCoefficientCohomology (q : ℕ) (W : X.Opens) :
    RH (baseAction φ (projectiveCoefficient φ F P)) q W ≃ₗ[R]
      P ⊗[R] RH (baseAction φ F) q W :=
  ((projectiveCoefficientCohomologyHomEquiv φ F P q W).trans
    (homDualTensorEquiv R P _).symm).trans (TensorProduct.comm R _ P)

/-- Characterization by evaluation; this makes the comparison independent of dual-basis choices. -/
theorem projectiveCoefficientCohomology_spec (q : ℕ) (W : X.Opens)
    (x : RH (baseAction φ (projectiveCoefficient φ F P)) q W) (l : Module.Dual R P) :
    tensorToHomDual R P _ ((TensorProduct.comm R P _)
      (projectiveCoefficientCohomology φ F P q W x)) l =
        cohomologyLinearMapOn φ (projectiveCoefficientEval φ F P l) q W x := by
  change (homDualTensorEquiv R P _) ((TensorProduct.comm R _ P).symm
    ((TensorProduct.comm R _ P) ((homDualTensorEquiv R P _).symm _))) l = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Pure tensors in cohomology come from the actual sheaf map `s ↦ p ⊗ s`. -/
theorem projectiveCoefficientCohomology_tensorWith (q : ℕ) (W : X.Opens)
    (p : P) (x : RH (baseAction φ F) q W) :
    projectiveCoefficientCohomology φ F P q W
      (cohomologyLinearMapOn φ (projectiveCoefficientTensorWith φ F P p) q W x) =
        p ⊗ₜ[R] x := by
  apply (TensorProduct.comm R P _).injective
  apply (homDualTensorEquiv R P _).injective
  ext l
  change tensorToHomDual R P _ ((TensorProduct.comm R P _) _) l =
    tensorToHomDual R P _ ((TensorProduct.comm R P _) _) l
  rw [projectiveCoefficientCohomology_spec]
  change H'map (evalHom (baseAction φ F) (Module.Dual R P) l) q W
    (H'map (coordHom (baseAction φ F) (Module.Dual R P) (Module.Dual.eval R P p)) q W x) = _
  rw [← H'map_comp, coordHom_comp_evalHom]
  rfl

end ArithCoh.TwistGeneration
