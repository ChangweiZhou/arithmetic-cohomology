module
public import RequestProject.Jorgenson.Degeneration.SpinCollarRadialCore
public import RequestProject.Jorgenson.Degeneration.SpinCentralAnnulusTests
@[expose] public noncomputable section
open Set Filter
open scoped Topology Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem originalRadialCore_zero_of_eventuallyZero (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    (f : RadialTest) (r : ℝ) (he : (f : ℝ → ℂ) =ᶠ[𝓝 r] (fun _ => 0)) :
    testAdjoint ℓ k hℓ (testFactor ℓ k hℓ f) r = 0 := by
  rw [testAdjoint_testFactor_apply, he.eq_of_nhds,
    he.deriv.deriv_eq]
  simp

theorem centralRadialCore_zero (τ : Plumbing.Parameter) (n : ℤ)
    (v : 𝓓(centralLogStrip τ,ℂ)) (r : ℝ)
    (hs : orientedCoordinate (Real.pi/τ.logLength) r ∉ centralLogStrip τ) :
    testAdjoint (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
      (plumbingModeLength_ne_zero τ)
      (testFactor (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
        (plumbingModeLength_ne_zero τ) (plumbingRadialTest τ (centralProfile τ v))) r = 0 := by
  have hn : orientedCoordinate (Real.pi/τ.logLength) r ∉ tsupport v :=
    fun h => hs (v.tsupport_subset h)
  have he := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    (orientedCoordinate_contDiff (Real.pi/τ.logLength)).continuous.continuousAt
  exact originalRadialCore_zero_of_eventuallyZero _ _ _ _ r he
end ArithCoh.Jorgenson.Degeneration.Spin
