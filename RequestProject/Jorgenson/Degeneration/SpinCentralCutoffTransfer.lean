module
public import RequestProject.Jorgenson.Degeneration.SpinCentralAnnulusTests
public import RequestProject.Jorgenson.Degeneration.SpinInverseFermiSmooth
public import RequestProject.Jorgenson.Degeneration.SpinPlumbingRadialTests
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffGraph
public import RequestProject.Jorgenson.Degeneration.SpinRadialLogProfileMass
@[expose] public noncomputable section
open Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

def realChartSmoothMultiplierTest {Ω : Opens ℝ} (B : ℝ → ℂ)
    (hB : ContDiffOn ℝ ∞ B Ω) (f : 𝓓(Ω,ℂ)) : 𝓓(Ω,ℂ) where
  toFun s := B s * f s
  contDiff' := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s ∈ tsupport f
    · exact (hB.contDiffAt (Ω.isOpen.mem_nhds (f.tsupport_subset hs))).mul f.contDiff.contDiffAt
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      exact (notMem_tsupport_iff_eventuallyEq.mp hs).mono (fun t ht => by
        change f t = 0 at ht
        simp only [ht,mul_zero])
  hasCompactSupport' := f.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans f.tsupport_subset

theorem inverseFermi_central_smooth (τ : Plumbing.Parameter) :
    ContDiffOn ℝ ∞ (inverseOrientedCoordinate (Real.pi/τ.logLength)) (centralLogStrip τ) := by
  have hl : -Real.pi/(Real.pi/τ.logLength) = -τ.logLength := by field_simp
  apply (inverseOrientedCoordinate_contDiffOn (div_pos Real.pi_pos τ.logLength_pos)).mono
  intro s hs
  rw [hl]
  exact centralLogStrip_subset τ hs

def centralCutoffLogTest (τ : Plumbing.Parameter) (ψ : 𝓓(centralLogStrip τ,ℂ))
    (f : RadialTest) : 𝓓(centralLogStrip τ,ℂ) :=
  realChartSmoothMultiplierTest (fun s => f (inverseOrientedCoordinate (Real.pi/τ.logLength) s))
    (f.contDiff.comp_contDiffOn (inverseFermi_central_smooth τ)) ψ

theorem centralCutoffLogTest_radial (τ : Plumbing.Parameter)
    (ψ : 𝓓(centralLogStrip τ,ℂ)) (f : RadialTest) :
    plumbingRadialTest τ (centralProfile τ (centralCutoffLogTest τ ψ f)) =
      radialTestProduct (plumbingRadialTest τ (centralProfile τ ψ)) f := by
  ext r
  change f (inverseOrientedCoordinate (Real.pi/τ.logLength)
      (orientedCoordinate (Real.pi/τ.logLength) r)) *
        ψ (orientedCoordinate (Real.pi/τ.logLength) r) =
      ψ (orientedCoordinate (Real.pi/τ.logLength) r) * f r
  rw [inverseOrientedCoordinate_oriented (div_pos Real.pi_pos τ.logLength_pos)]
  ring
theorem centralCutoffLogTest_multiplier (τ : Plumbing.Parameter)
    (ψ : 𝓓(centralLogStrip τ,ℂ)) (f : RadialTest) :
    radialBoundedMultiplier
        (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
        (testL2 f) =
      testL2 (plumbingRadialTest τ (centralProfile τ (centralCutoffLogTest τ ψ f))) := by
  rw [radialBoundedMultiplier_onTest,centralCutoffLogTest_radial]

end ArithCoh.Jorgenson.Degeneration.Spin
