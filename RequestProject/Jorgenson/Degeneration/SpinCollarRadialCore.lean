module
public import RequestProject.Jorgenson.Degeneration.SpinFermiSeparatedOperator
public import RequestProject.Jorgenson.Degeneration.SpinPlumbingRadialTests
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianCore
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestLaplacian
@[expose] public noncomputable section
open scoped Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def plumbingModeLength_ne_zero (τ : Plumbing.Parameter) :
    2*Real.pi*(Real.pi/τ.logLength) ≠ 0 :=
  ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (div_pos Real.pi_pos τ.logLength_pos))

theorem collarSecondOrder_originalRadialCore (τ : Plumbing.Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) (r φ : ℝ) :
    weightedSecondOrderCoefficient
      (fun z => (Plumbing.modelDensity τ z.re : ℂ))
      (fun z => (logFrameMetric (Real.pi/τ.logLength) z.re : ℂ))
      (complexModeCoefficient n v)
      ((orientedCoordinate (Real.pi/τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I) =
      testAdjoint (2*Real.pi*(Real.pi/τ.logLength)) (frequency n (1/2))
        (plumbingModeLength_ne_zero τ)
        (testFactor (2*Real.pi*(Real.pi/τ.logLength)) (frequency n (1/2))
          (plumbingModeLength_ne_zero τ) (plumbingRadialTest τ v)) r *
        angularMode n (1/2) (φ/(2*Real.pi)) := by
  rw [testAdjoint_testFactor_apply]
  exact collarSecondOrder_fermi τ n v (deriv v) (deriv (deriv v))
    (fun s => ((contDiff_infty_iff_deriv.mp v.contDiff).1 s).hasDerivAt)
    (fun s => ((contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp v.contDiff).2).1 s).hasDerivAt) r φ

theorem plumbingRadialTest_mem_originalLaplacian (τ : Plumbing.Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) :
    testL2 (plumbingRadialTest τ v) ∈
      (closedRadialLaplacian (2*Real.pi*(Real.pi/τ.logLength)) (frequency n (1/2))
        (plumbingModeLength_ne_zero τ)).domain :=
  testL2_mem_laplacianDomain _ _ _ _
end ArithCoh.Jorgenson.Degeneration.Spin
