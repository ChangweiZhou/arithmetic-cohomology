module
public import RequestProject.Jorgenson.Degeneration.SpinPlumbingRadialTests
public import RequestProject.Jorgenson.Degeneration.SpinCentralAnnulusTests

/-! Literal linear test factories for the actual collar comparison maps. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Plumbing

def centralProfileLinear (τ : Parameter) :
    𝓓(centralLogStrip τ,ℂ) →ₗ[ℂ] 𝓓(annulusLogStrip τ,ℂ) where
  toFun := centralProfile τ
  map_add' v w := by ext s; rfl
  map_smul' c v := by ext s; rfl

def annulusModeTestLinear (τ : Parameter) (n : ℤ) :
    𝓓(annulusLogStrip τ,ℂ) →ₗ[ℂ] 𝓓(τ.neck,ℂ) where
  toFun := annulusModeTest τ n
  map_add' v w := by
    ext z
    change regularAnnulusMode n (v+w) z = regularAnnulusMode n v z + regularAnnulusMode n w z
    by_cases hz : z = 0
    · subst z; simp only [regularAnnulusMode_zero,add_zero]
    · simp only [regularAnnulusMode_eq _ _ hz,annulusModeCoefficient,Pi.add_apply]
      ring
  map_smul' c v := by
    ext z
    change regularAnnulusMode n (c • v) z = c * regularAnnulusMode n v z
    by_cases hz : z = 0
    · subst z; simp only [regularAnnulusMode_zero,mul_zero]
    · simp only [regularAnnulusMode_eq _ _ hz,annulusModeCoefficient,Pi.smul_apply,smul_eq_mul]
      ring

def plumbingRadialTestLinear (τ : Parameter) :
    𝓓(annulusLogStrip τ,ℂ) →ₗ[ℂ] RadialTest where
  toFun := plumbingRadialTest τ
  map_add' v w := by ext r; rfl
  map_smul' c v := by ext r; rfl

end ArithCoh.Jorgenson.Degeneration.Spin
