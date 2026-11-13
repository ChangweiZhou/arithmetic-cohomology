module

public import RequestProject.Theta.Surface.WedgeIntegral
public import RequestProject.Archimedean.ChartWirtinger

/-!
# Riemann's theorem, layer R5: complex Stokes `∫_M ∂̄F ∧ ω = 0` on the abstract atlas

Plan step R5 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). For a function `F : M → ℂ` whose real
and imaginary parts are smooth in every chart, and a holomorphic form `ω ∈ holForms S`,

  `Σᵢ ∫_{targetᵢ} ρᵢ(φᵢ⁻¹ z) · ∂̄(F ∘ φᵢ⁻¹)(z) · ωᵢ(z) dA = 0`

(`sum_integral_dbar_mul_holForm_eq_zero`). This is the global Stokes theorem that replaces the
boundary of a cut polygon. It is reduced to the real Stokes theorem `formWedge_dForm_eq_zero`:
pointwise, `∂̄φ · a = ½ (cw(dφ, Re(−i a ·)) − i cw(dφ, Re(a ·)))` for real `φ`
(`dbar_ofReal_mul_eq_cw`), and `Re ω`, `Re (−i ω)` are closed real forms.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean (localDbar dbarCoefficient_apply)

universe u

/-- `∂̄(u + i v) = ½ (u_x + i u_y) + (i/2)(v_x + i v_y)` from the real derivatives. -/
theorem localDbar_re_add_im {u v : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    localDbar (fun w => (u w : ℂ) + I * v w) z =
      (2 : ℂ)⁻¹ * ((fderiv ℝ u z 1 : ℂ) + I * fderiv ℝ u z I) +
        I * ((2 : ℂ)⁻¹ * ((fderiv ℝ v z 1 : ℂ) + I * fderiv ℝ v z I)) := by
  have hF : HasFDerivAt (fun w => (u w : ℂ) + I * v w)
      (ofRealCLM.comp (fderiv ℝ u z) + I • ofRealCLM.comp (fderiv ℝ v z)) z := by
    have h1 := (ofRealCLM.hasFDerivAt (x := u z)).comp z hu.hasFDerivAt
    have h2 := ((ofRealCLM.hasFDerivAt (x := v z)).comp z hv.hasFDerivAt).const_smul I
    exact h1.add h2
  rw [ArithCoh.Archimedean.localDbar, hF.fderiv, dbarCoefficient_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ofRealCLM_apply, smul_eq_mul]
  ring

/-- **The pointwise identity**: `∂̄(u + iv) · a` in terms of the four real wedge densities. -/
theorem dbar_mul_eq_cw {u v : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (a : ℂ) :
    localDbar (fun w => (u w : ℂ) + I * v w) z * a =
      (2 : ℂ)⁻¹ * ((cw (fderiv ℝ u z) (reMulCLM (-I * a)) : ℂ) -
        I * cw (fderiv ℝ u z) (reMulCLM a) + I * cw (fderiv ℝ v z) (reMulCLM (-I * a)) +
          cw (fderiv ℝ v z) (reMulCLM a)) := by
  rw [localDbar_re_add_im hu hv]
  simp only [cw, reMulCLM_apply]
  apply Complex.ext <;>
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
      neg_re, neg_im, inv_re, inv_im, normSq_ofNat, re_ofNat, im_ofNat, one_re, one_im] <;>
    ring

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- **Complex Stokes on a compact surface**: `∫_M ∂̄F ∧ ω = 0` for chart-smooth `F` and
holomorphic `ω₀`, written through a smooth chart partition. -/
theorem sum_integral_dbar_mul_holForm_eq_zero [CompactSpace M] [T2Space M]
    (P : SmoothChartPartition S) {F : M → ℂ} (hu : ChartSmooth S fun p => (F p).re)
    (hv : ChartSmooth S fun p => (F p).im) (ω₀ : holForms S) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
      ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
        (localDbar (F ∘ (S.chart i).symm) z * ω₀.1 i z) = 0 := by
  letI := S.fintype
  set u : M → ℝ := fun p => (F p).re
  set v : M → ℝ := fun p => (F p).im
  set ηm : holForms S := (-I) • ω₀
  have hηm : ∀ i z, ηm.1 i z = -I * ω₀.1 i z := fun i z => rfl
  have hF : ∀ i, F ∘ (S.chart i).symm =
      fun w => ((u ∘ (S.chart i).symm) w : ℂ) + I * (v ∘ (S.chart i).symm) w := by
    intro i; funext w
    simp only [Function.comp_apply, u, v]
    rw [mul_comm I]; exact (Complex.re_add_im _).symm
  set ρ : S.ι → ℂ → ℝ := fun i z => P.toPartitionOfUnity i ((S.chart i).symm z)
  -- the four real wedge densities
  set A : S.ι → ℂ → ℝ := fun i z => ρ i z * cw (fderiv ℝ (u ∘ (S.chart i).symm) z) (reMulCLM (ηm.1 i z))
  set B : S.ι → ℂ → ℝ := fun i z => ρ i z * cw (fderiv ℝ (u ∘ (S.chart i).symm) z) (reMulCLM (ω₀.1 i z))
  set C : S.ι → ℂ → ℝ := fun i z => ρ i z * cw (fderiv ℝ (v ∘ (S.chart i).symm) z) (reMulCLM (ηm.1 i z))
  set D : S.ι → ℂ → ℝ := fun i z => ρ i z * cw (fderiv ℝ (v ∘ (S.chart i).symm) z) (reMulCLM (ω₀.1 i z))
  have hint : ∀ (φ : M → ℝ) (hφ : ChartSmooth S φ) (η : holForms S) (i : S.ι),
      IntegrableOn (fun z => ρ i z * cw (fderiv ℝ (φ ∘ (S.chart i).symm) z) (reMulCLM (η.1 i z)))
        (S.chart i).target :=
    fun φ hφ η i => integrableOn_wedge_density P.toChartPartition (dForm φ hφ)
      (realPartForm η).toSmooth i
  have hW : ∀ (φ : M → ℝ) (hφ : ChartSmooth S φ) (η : holForms S),
      ∑ i, ∫ z in (S.chart i).target,
        ρ i z * cw (fderiv ℝ (φ ∘ (S.chart i).symm) z) (reMulCLM (η.1 i z)) = 0 :=
    fun φ hφ η => formWedge_dForm_eq_zero P hφ (realPartForm η).toSmooth
      (RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm η))
  have hpt : ∀ i, ∀ z ∈ (S.chart i).target,
      ((ρ i z : ℝ) : ℂ) * (localDbar (F ∘ (S.chart i).symm) z * ω₀.1 i z) =
        (2 : ℂ)⁻¹ * ((A i z : ℂ) - I * B i z + I * C i z + D i z) := by
    intro i z hz
    rw [hF i, dbar_mul_eq_cw (hu.differentiableAt hz) (hv.differentiableAt hz), ← hηm]
    simp only [A, B, C, D, ofReal_mul]
    ring
  have hi : ∀ i, ∫ z in (S.chart i).target,
      ((ρ i z : ℝ) : ℂ) * (localDbar (F ∘ (S.chart i).symm) z * ω₀.1 i z) =
        (2 : ℂ)⁻¹ * (((∫ z in (S.chart i).target, A i z : ℝ) : ℂ) -
          I * (∫ z in (S.chart i).target, B i z : ℝ) +
          I * (∫ z in (S.chart i).target, C i z : ℝ) + (∫ z in (S.chart i).target, D i z : ℝ)) := by
    intro i
    rw [setIntegral_congr_fun (S.chart i).open_target.measurableSet (hpt i)]
    set μ := volume.restrict (S.chart i).target
    have iA : Integrable (fun z => (A i z : ℂ)) μ := (hint u hu ηm i).ofReal
    have iB : Integrable (fun z => I * (B i z : ℂ)) μ := ((hint u hu ω₀ i).ofReal).const_mul I
    have iC : Integrable (fun z => I * (C i z : ℂ)) μ := ((hint v hv ηm i).ofReal).const_mul I
    have iD : Integrable (fun z => (D i z : ℂ)) μ := (hint v hv ω₀ i).ofReal
    have iAB : Integrable (fun z => (A i z : ℂ) - I * B i z) μ := iA.sub iB
    have iABC : Integrable (fun z => (A i z : ℂ) - I * B i z + I * C i z) μ := iAB.add iC
    rw [integral_const_mul, integral_add iABC iD, integral_add iAB iC, integral_sub iA iB,
      integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      integral_complex_ofReal, integral_complex_ofReal]
  rw [Finset.sum_congr rfl fun i _ => hi i, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← ofReal_sum]
  have h1 := hW u hu ηm
  have h2 := hW u hu ω₀
  have h3 := hW v hv ηm
  have h4 := hW v hv ω₀
  simp only [A, B, C, D] at *
  rw [h1, h2, h3, h4]
  simp

end ArithCoh.Theta
