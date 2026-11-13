module

public import RequestProject.Theta.Support.RiemannPlanarResidue
public import RequestProject.Archimedean.ComplexFibrePartitionDbar

/-!
# Riemann's theorem, layer R3 (continued): planar integration by parts against a cutoff

Plan step R3 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`).

* `integrable_mul_of_tsupport_subset`: `φ g` is integrable for continuous compactly supported `φ`
  with support in `Ω₀` and `g` continuous on `Ω₀`;
* `localDbar_mul`: the product rule for `∂̄`;
* **`integral_localDbar_mul_smooth`**: `∫ ∂̄χ · s = −∫ χ · ∂̄s` for `s` smooth on `Ω₀`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions ContDiff

namespace ArithCoh.Theta

open ArithCoh.Archimedean (localDbar dbarCoefficient dbarCoefficient_apply)

variable {Ω₀ : Opens ℂ}

theorem integrable_mul_of_tsupport_subset {φ g : ℂ → ℂ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω₀) (hg : ContinuousOn g Ω₀) :
    Integrable fun z => φ z * g z := by
  have hc : Continuous fun z => φ z * g z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ (Ω₀ : Set ℂ)
    · exact hφ.continuousAt.mul (hg.continuousAt (Ω₀.isOpen.mem_nhds hz))
    · have hz' : z ∉ tsupport φ := fun h => hz (hφs h)
      have h0 : (fun z => φ z * g z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz'] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
      exact continuousAt_const.congr h0.symm
  exact hc.integrable_of_hasCompactSupport hφc.mul_right

/-- The product rule for `∂̄`. -/
theorem localDbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    localDbar (fun w => f w * g w) z = localDbar f z * g z + f z * localDbar g z := by
  rw [ArithCoh.Archimedean.localDbar, fderiv_fun_mul hf hg]
  simp only [map_add, map_smul, smul_eq_mul, ArithCoh.Archimedean.localDbar]
  ring

/-- **Integration by parts against a cutoff**: `∫ ∂̄χ · s = −∫ χ · ∂̄s`. -/
theorem integral_localDbar_mul_smooth (χ : 𝓓(Ω₀, ℂ)) {s : ℂ → ℂ}
    (hs : ContDiffOn ℝ ∞ s Ω₀) :
    ∫ z, localDbar χ z * s z = -∫ z, χ z * localDbar s z := by
  set q := ArithCoh.Archimedean.chartSupportedComplexCoefficientTest χ s hs
  have hq0 := ArithCoh.Archimedean.integral_test_localDbar_eq_zero q
  have hχd : Differentiable ℝ χ := χ.contDiff.differentiable (by simp)
  have hpt : ∀ z, localDbar q z = localDbar χ z * s z + χ z * localDbar s z := by
    intro z
    by_cases hz : z ∈ (Ω₀ : Set ℂ)
    · have hsd : DifferentiableAt ℝ s z :=
        (hs.differentiableOn (by simp)).differentiableAt (Ω₀.isOpen.mem_nhds hz)
      exact localDbar_mul (hχd z) hsd
    · have hz' : z ∉ tsupport (χ : ℂ → ℂ) := fun h => hz (χ.tsupport_subset h)
      have hev : ∀ᶠ w in 𝓝 z, w ∉ tsupport (χ : ℂ → ℂ) :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hz'
      have hχ0 : (χ : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => 0 :=
        hev.mono fun w hw => image_eq_zero_of_notMem_tsupport hw
      have hq0' : (q : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => 0 := hev.mono fun w hw => by
        change χ w * s w = 0
        rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
      have hd0 : ∀ {F : ℂ → ℂ}, F =ᶠ[𝓝 z] (fun _ => 0) → localDbar F z = 0 := fun hF => by
        rw [ArithCoh.Archimedean.localDbar, hF.fderiv_eq]
        simp
      rw [hd0 hq0', hd0 hχ0, hχ0.self_of_nhds]
      simp
  have hdχ : Integrable fun z => localDbar χ z * s z :=
    integrable_localDbar_mul χ hs.continuousOn
  have hχs : Integrable fun z => χ z * localDbar s z := by
    refine integrable_mul_of_tsupport_subset χ.contDiff.continuous χ.hasCompactSupport
      χ.tsupport_subset ?_
    have := (hs.continuousOn_fderiv_of_isOpen Ω₀.isOpen (by simp)).clm_apply
      (continuousOn_const (c := (1 : ℂ)))
    have h2 := (hs.continuousOn_fderiv_of_isOpen Ω₀.isOpen (by simp)).clm_apply
      (continuousOn_const (c := I))
    have : ContinuousOn (fun z => (2 : ℂ)⁻¹ * (fderiv ℝ s z 1 + I * fderiv ℝ s z I)) Ω₀ :=
      continuousOn_const.mul (this.add (continuousOn_const.mul h2))
    refine this.congr fun z _ => ?_
    simp [ArithCoh.Archimedean.localDbar, dbarCoefficient_apply]
  have := integral_add hdχ hχs
  simp only [← hpt] at this
  change ∫ z, localDbar q z = _ at this
  rw [hq0] at this
  linear_combination -this

end ArithCoh.Theta
