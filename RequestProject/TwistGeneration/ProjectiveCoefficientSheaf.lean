module

public import RequestProject.BaseLinear.SchemeAction

/-!
# Genuine finite-projective coefficients for module-sheaf cohomology

For a scheme over a ring `R`, the coefficient sheaf is the actual module sheaf
`Hom_R(Pᵛ,F)`.  For finite projective `P`, its sections are canonically
`P ⊗[R] Γ(F,W)`, compatibly with restriction.  The all-degree comparison uses
Mathlib's actual `Sheaf.H'` and the existing finite-dual-basis retract proof.
Neither a basis of `P` nor a cohomology-comparison hypothesis is supplied.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct
open ArithCoh.Curves ArithCoh.SheafCoh

namespace ArithCoh.TwistGeneration

variable {X : Scheme.{0}} {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤))

/-- Canonical base multiplication, retaining its actual `𝒪_X`-linearity. -/
def coefficientBaseAct (F : X.Modules) (r : R) : F ⟶ F :=
  ⟨PresheafOfModules.homMk (baseAct φ F r).val (fun W a s => by
    change baseSec φ W.unop r • (a • s) = a • (baseSec φ W.unop r • s)
    change Γ(X, W.unop) at a
    change Γ(F, W.unop) at s
    exact @smul_comm Γ(X, W.unop) Γ(X, W.unop) Γ(F, W.unop)
      inferInstance inferInstance inferInstance (baseSec φ W.unop r) a s)⟩

/-- The base action comes from the specified structure map, not a new scalar structure. -/
def coefficientBaseAction (F : X.Modules) : ModulesRAction R F where
  act := coefficientBaseAct φ F
  act_one := by
    apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    exact (baseAction φ F).act_one
  act_mul r s := by
    apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    exact (baseAction φ F).act_mul r s
  act_add r s := by
    apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    exact (baseAction φ F).act_add r s

@[simp] theorem coefficientBaseAction_toAb (F : X.Modules) :
    (coefficientBaseAction φ F).toAb = baseAction φ F := rfl

/-- An actual module sheaf realizing `P ⊗_R F` when `P` is finite projective. -/
def projectiveCoefficient (F : X.Modules) (P : Type) [AddCommGroup P] [Module R P] :
    X.Modules := coeffModule (coefficientBaseAction φ F) (Module.Dual R P)

/-- The unit coefficient `R` recovers the original module sheaf. -/
def projectiveCoefficient_self (F : X.Modules) : projectiveCoefficient φ F R ≅ F :=
  coeffModuleDualSelfIso (coefficientBaseAction φ F)

variable (F : X.Modules) (P : Type) [AddCommGroup P] [Module R P]

/-- Evaluation against a dual functional is an actual module-sheaf morphism. -/
def projectiveCoefficientEval (l : Module.Dual R P) :
    projectiveCoefficient φ F P ⟶ F :=
  evalModuleHom (coefficientBaseAction φ F) (Module.Dual R P) l

/-- The actual map `s ↦ p ⊗ s` into the coefficient sheaf. -/
def projectiveCoefficientTensorWith (p : P) : F ⟶ projectiveCoefficient φ F P :=
  coordModuleHom (coefficientBaseAction φ F) (Module.Dual R P) (Module.Dual.eval R P p)

/-- The concrete Hom description, with the same canonical base-module structure. -/
def coefficientSectionsHomEquiv (W : X.Opens) :
    RSec (baseAction φ (projectiveCoefficient φ F P)) W ≃ₗ[R]
      (Module.Dual R P →ₗ[R] RSec (baseAction φ F) W) where
  toFun s := { toFun := s.1, map_add' := map_add s.1, map_smul' := s.2 }
  invFun s := ⟨s.toAddMonoidHom, s.map_smul⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Module.Finite R P] [Module.Projective R P]

/-- Sectionwise tensor identification on every open.  Thus the actual coefficient
sheaf is the tensor sheaf itself, not an abstract cohomology model. -/
def projectiveCoefficientTensorSections (W : X.Opens) :
    P ⊗[R] RSec (baseAction φ F) W ≃ₗ[R]
      RSec (baseAction φ (projectiveCoefficient φ F P)) W :=
  ((TensorProduct.comm R P _).trans (homDualTensorEquiv R P _)).trans
    (coefficientSectionsHomEquiv φ F P W).symm

@[simp] theorem projectiveCoefficientTensorSections_tmul (W : X.Opens)
    (p : P) (s : RSec (baseAction φ F) W) (l : Module.Dual R P) :
    (projectiveCoefficientTensorSections φ F P W (p ⊗ₜ[R] s)).1 l =
      (l p) • s := rfl

/-- The tensor identification commutes with the actual sheaf restrictions. -/
theorem projectiveCoefficientTensorSections_restrict {W V : X.Opens} (h : V ≤ W)
    (t : P ⊗[R] RSec (baseAction φ F) W) :
    rres (baseAction φ (projectiveCoefficient φ F P)) h
        (projectiveCoefficientTensorSections φ F P W t) =
      projectiveCoefficientTensorSections φ F P V
        ((rres (baseAction φ F) h).lTensor P t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p s =>
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro l
    change rres (baseAction φ F) h ((l p) • s) =
      (l p) • rres (baseAction φ F) h s
    exact (rres (baseAction φ F) h).map_smul _ _
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The comparison also respects multiplication by actual local functions. -/
theorem projectiveCoefficientTensorSections_osmul (W : X.Opens)
    (a : Γ(X, W)) (p : P) (s : RSec (baseAction φ F) W) :
    projectiveCoefficientTensorSections φ F P W (p ⊗ₜ[R] (osmul a s : RSec (baseAction φ F) W)) =
      coeffOSmul (coefficientBaseAction φ F) (Module.Dual R P) W a
        (projectiveCoefficientTensorSections φ F P W (p ⊗ₜ[R] s)) := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro l
  exact (coefficientBaseAction φ F).smul_osmul W (l p) a s

end ArithCoh.TwistGeneration
