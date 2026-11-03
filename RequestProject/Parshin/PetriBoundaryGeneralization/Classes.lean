import RequestProject.Parshin.PicardGeneralMechanism.Classes
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriBoundaryGeneralization
variable {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
/-- Pullback computation in rational class modules. The actual clutching
pullbacks and genus-one/two relations are explicit geometric inputs. -/
theorem separating_boundary_restriction (pullback : A →ₗ[ℚ] B)
    (lambda delta₀ delta₁ : A) (lambdaM lambdaE delta₀M delta₀E delta₁M psiP psiQ : B)
    (hlambda : pullback lambda = lambdaM+lambdaE)
    (hdelta₀ : pullback delta₀ = delta₀M+delta₀E)
    (hdelta₁ : pullback delta₁ = -psiP-psiQ+delta₁M)
    (hM : (10:ℚ) • lambdaM = delta₀M+(2:ℚ) • delta₁M)
    (hE : (12:ℚ) • lambdaE = delta₀E) (hpsi : psiQ=lambdaE) :
    pullback ((9:ℚ) • lambda-delta₀-(3:ℚ) • delta₁) =
      (3:ℚ) • psiP-lambdaM-delta₁M := by
  have hdM : delta₀M=(10:ℚ) • lambdaM-(2:ℚ) • delta₁M :=
    eq_sub_iff_add_eq.mpr hM.symm
  simp only [map_sub,map_smul,hlambda,hdelta₀,hdelta₁,hdM,← hE,hpsi]
  module
/-- The residual Petri class follows from supplied GRR identities; this does
not manufacture an integral section or a moduli-space divisor. -/
theorem residual_class_from_grr (lambda lambda₂ kappa delta₀ delta₁ petri : A)
    (h₁ : (12:ℚ) • lambda=kappa+(delta₀+delta₁))
    (h₂ : (12:ℚ) • lambda₂=(13:ℚ) • kappa+(delta₀+delta₁))
    (hI : petri=lambda₂-(4:ℚ) • lambda) :
    petri-(2:ℚ) • delta₁=(9:ℚ) • lambda-delta₀-(3:ℚ) • delta₁ := by
  have hh := PicardGeneralMechanism.grr_class_relation lambda lambda₂ kappa (delta₀+delta₁) petri h₁ h₂ hI
  have hp : petri=(9:ℚ) • lambda-(delta₀+delta₁) := eq_sub_iff_add_eq.mpr hh.symm
  rw [hp]
  module
end ArithCoh.Parshin.PetriBoundaryGeneralization
