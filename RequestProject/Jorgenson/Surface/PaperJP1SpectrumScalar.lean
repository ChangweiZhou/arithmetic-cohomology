module

public import RequestProject.Jorgenson.Surface.PaperJP1SpectrumSpin

/-!
# The scalar spectrum of `P¹`: `P1ScalarSpectrumIdentification`

The trivial line `O` on `P¹` with the round metric: cocycle `1`, area density `4/w²`, unit line
metric, so the AtlasPort `L²` pairing is `∫_ℂ f̄ g · 4/w² = L²(ℂ, muO)` (`muO = 4/w² dA`).

* `FY Y = Y ∘ σ⁻¹` for real polynomials `Y` on `ℝ³`; `FY_inv`: `FY Y (1/w) = FY (reflP Y) w`
  (`σ⁻¹(1/w) = R σ⁻¹(w)`, `R = diag(1,−1,−1)`), so `(FY Y, FY (reflP Y))` is a smooth section
  `scalSec Y` of `O`.
* `scalSec_eigen`: for `Y ∈ H n`, `⟪∂̄s, ∂̄v⟫ = (n(n+1)/4) ⟪s, v⟫` for every smooth `v`
  (`eigen_pairing`, `dz_localDbar_ofReal`, `p1Laplacian_harmonic_ah`).
* `Vsec n`: the complex span of `scalSec` on a basis of `H n`; `finrank_Vsec : 2n+1`
  (real polynomials vanishing on `S²` vanish, `stereoInv_stereo`).
* Orthogonality of different `n` (self-adjoint resolvent), completeness by Stone–Weierstrass in
  `L²(ℂ, muO)` (as in `ForwardSphereSpinL2.eq_zero_of_orthogonal_sections`), and the transfer
  `closure_span_transfer` give the Hilbert basis `p1ScalarBasis`.
* `p1ScalarSpectrumIdentification : P1ScalarSpectrumIdentification`.
-/

@[expose] public noncomputable section

open Set Topology Filter MeasureTheory MvPolynomial
open scoped ContDiff InnerProductSpace ComplexConjugate NNReal ENNReal Laplacian
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.ForwardSphere.Spectrum ArithCoh.Jorgenson.ForwardSphere

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum

/-! ### `Y ∘ σ⁻¹` -/

/-- `Y ∘ σ⁻¹`. -/
def FY (Y : Poly3) (z : ℂ) : ℝ := evalE Y (stereoInv z)

theorem contDiff_Nz : ContDiff ℝ ∞ Nz := by
  unfold Nz
  exact (contDiff_const.add (Complex.reCLM.contDiff.pow 2)).add (Complex.imCLM.contDiff.pow 2)

theorem contDiff_stereoInv : ContDiff ℝ ∞ fun z => (stereoInv z : E3) := by
  apply contDiff_piLp'
  intro j
  have hN : ∀ z, Nz z ≠ 0 := fun z => (Nz_pos z).ne'
  have e : (fun z => (stereoInv z : E3) j) = fun z =>
      (vec3 (2 * z.re / Nz z) (2 * z.im / Nz z) ((z.re ^ 2 + z.im ^ 2 - 1) / Nz z)) j := by
    funext z; rw [stereoInv_coe]
  rw [e]
  fin_cases j
  · exact (contDiff_const.mul Complex.reCLM.contDiff).div contDiff_Nz hN
  · exact (contDiff_const.mul Complex.imCLM.contDiff).div contDiff_Nz hN
  · exact (((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub
      contDiff_const).div contDiff_Nz hN

theorem contDiff_FY (Y : Poly3) : ContDiff ℝ ∞ (FY Y) :=
  (contDiff_evalE Y).comp contDiff_stereoInv

theorem contDiff_FYc (Y : Poly3) : ContDiff ℝ ∞ fun z => (FY Y z : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_FY Y)

/-! ### The reflection `R = diag(1, −1, −1)` -/

/-- `R y = (y₀, −y₁, −y₂)`. -/
def reflE (y : E3) : E3 := vec3 (y 0) (-y 1) (-y 2)

/-- `Y ∘ R`. -/
def reflP (Y : Poly3) : Poly3 := aeval ![X 0, -X 1, -X 2] Y

theorem evalE_reflP (Y : Poly3) (y : E3) : evalE (reflP Y) y = evalE Y (reflE y) := by
  induction Y using MvPolynomial.induction_on with
  | C a => simp [reflP, evalE]
  | add p q hp hq => simp only [reflP, evalE, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [reflP, evalE, map_mul] at *
    rw [hp]
    congr 1
    fin_cases i <;> simp [reflE]

theorem stereoInv_inv {w : ℂ} (hw : w ≠ 0) : (stereoInv w⁻¹ : E3) = reflE (stereoInv w) := by
  rw [stereoInv_coe, stereoInv_coe, reflE]
  simp only [vec3_apply0, vec3_apply1, vec3_apply2, Nz, Complex.inv_re, Complex.inv_im]
  have hs : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hn : w.re ^ 2 + w.im ^ 2 ≠ 0 := by rw [← hs]; exact (Complex.normSq_pos.mpr hw).ne'
  have hN : 1 + w.re ^ 2 + w.im ^ 2 ≠ 0 := by positivity
  rw [hs]
  congr 1
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

theorem FY_inv (Y : Poly3) {w : ℂ} (hw : w ≠ 0) : FY Y w⁻¹ = FY (reflP Y) w := by
  rw [FY, FY, evalE_reflP, stereoInv_inv hw]

/-! ### Polynomials vanishing on `σ⁻¹(ℂ)` and at the north pole -/

theorem stereoInv_stereo (q : S2) (h : (q : E3) 2 ≠ 1) : stereoInv (stereo q) = q := by
  apply Subtype.ext
  have hsum := ArithCoh.Jorgenson.ForwardSphere.SpinL2.sum_sq_three q
  set a := (q : E3) 0
  set b := (q : E3) 1
  set c := (q : E3) 2
  have ht : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  rw [stereoInv_coe]
  have hre : (stereo q).re = a / (1 - c) := rfl
  have him : (stereo q).im = b / (1 - c) := rfl
  have hN : Nz (stereo q) = 2 / (1 - c) := by
    rw [Nz, hre, him]; field_simp; nlinarith
  rw [hN, hre, him]
  conv_rhs => rw [vec3_ext (v := (q : E3))]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  congr 1
  · field_simp; rfl
  · field_simp; rfl
  · field_simp; change _ = (1 - c) * 2 * c; nlinarith

theorem stereoInv_zero : (stereoInv 0 : E3) = vec3 0 0 (-1) := by
  rw [stereoInv_coe]; simp [Nz]

theorem restr_eq_zero_of_FY {Q : Poly3} (h1 : ∀ z, FY Q z = 0) (h2 : FY (reflP Q) 0 = 0) :
    restr Q = 0 := by
  ext q
  rw [restr_eq_evalE, ContinuousMap.zero_apply]
  by_cases hq : (q : E3) 2 = 1
  · have hsum := ArithCoh.Jorgenson.ForwardSphere.SpinL2.sum_sq_three q
    have ha : (q : E3) 0 = 0 := by nlinarith [sq_nonneg ((q : E3) 0), sq_nonneg ((q : E3) 1)]
    have hb : (q : E3) 1 = 0 := by nlinarith [sq_nonneg ((q : E3) 0), sq_nonneg ((q : E3) 1)]
    have he : (q : E3) = reflE (stereoInv 0) := by
      rw [stereoInv_zero, reflE, vec3_ext (v := (q : E3)), ha, hb, hq]; simp
    rw [he, ← evalE_reflP]
    exact h2
  · rw [← stereoInv_stereo q hq]
    exact h1 _

/-! ### The scalar atlas of `P¹` -/

/-- The trivial line `O`. -/
abbrev OX : LineAtlas ProjLine := surfaceScalarAtlas p1Atlas
abbrev OP : ComplexFibreFiniteFramePartition OX := surfaceScalarPartition p1Atlas
abbrev OA : ComplexFibreSmoothAreaDensity OX := surfaceScalarArea p1Atlas p1RoundMetric
abbrev OH : ComplexFibreSmoothLineCoefficientMetric OX := surfaceScalarMetric p1Atlas
abbrev OSec : Type := ComplexFibreLineEnergySection OX OP OA OH

def oidx : OX.ι → Bool := fun i => i

theorem oidx_inj : Function.Injective oidx := fun _ _ h => h

theorem ox_chart (i : OX.ι) : OX.chart i = p1Chart (oidx i) := rfl

def oN : OX.ι := false
def oS : OX.ι := true

theorem oidx_N : oidx oN = false := rfl
theorem oidx_S : oidx oS = true := rfl

theorem ox_coeff {z : ℂ} (hz : z ≠ 0) : OX.coeff oN oS z = 1 * z⁻¹ ^ 0 := by
  rw [pow_zero, mul_one]
  change scalarCoeff p1Atlas.chart false true z = 1
  exact scalarCoeff_of_mem _ ((mem_transition_source false true z).mpr (Or.inr hz))

theorem oa_weight (i : OX.ι) (z : ℂ) : OA.weight i z = roundWeight z := rfl

theorem oh_weight (i : OX.ι) (z : ℂ) : OH.weight i z = 1 := rfl

/-! ### The sections `Y ∘ σ⁻¹` -/

theorem FY_rel (Y : Poly3) :
    ∀ z : ℂ, z ≠ 0 → (FY Y z : ℂ) = OX.coeff oN oS z * (FY (reflP Y) z⁻¹ : ℂ) := by
  intro z hz
  rw [ox_coeff hz, ← FY_inv Y (inv_ne_zero hz), _root_.inv_inv]
  simp

/-- The smooth section `Y ∘ σ⁻¹` of `O`. -/
def scalSec (Y : Poly3) : OSec :=
  (complexFibreLineEnergySectionEquiv OX OP OA OH).symm
    (mkSec OX oidx oidx_inj ox_chart oN oidx_N oS oidx_S (fun z => (FY Y z : ℂ))
      (fun w => (FY (reflP Y) w : ℂ)) (contDiff_FYc Y) (contDiff_FYc (reflP Y)) (FY_rel Y))

theorem coef_scalSec (Y : Poly3) :
    coef OX (complexFibreLineEnergySectionEquiv OX OP OA OH (scalSec Y)) oN =
      fun z => (FY Y z : ℂ) := by
  rw [scalSec, LinearEquiv.apply_symm_apply]
  exact coef_mkSec OX oidx oidx_inj ox_chart oN oidx_N oS oidx_S _ _ _ _ _

theorem coef_scalSec_apply (Y : Poly3) (z : ℂ) :
    coef OX (complexFibreLineEnergySectionEquiv OX OP OA OH (scalSec Y)) oN z = (FY Y z : ℂ) :=
  congrFun (coef_scalSec Y) z

theorem coefS_scalSec (Y : Poly3) (w : ℂ) :
    coef OX (complexFibreLineEnergySectionEquiv OX OP OA OH (scalSec Y)) oS w =
      (FY (reflP Y) w : ℂ) := by
  classical
  rw [scalSec, LinearEquiv.apply_symm_apply]
  simp only [coef, complexFibreOriginalLineCoefficient,
    dif_pos (mem_target OX oidx ox_chart oS w)]
  rfl

/-- `Y ∘ σ⁻¹` is `restr Y ∘ σ⁻¹`. -/
theorem FY_eq_restr (Y : Poly3) : FY Y = fun w => restr Y (stereoInv w) := by
  funext w; rw [FY, restr_eq_evalE]

/-- **Eigen-sections**: for `Y ∈ H n`, `⟪∂̄s, ∂̄v⟫ = (n(n+1)/4) ⟪s, v⟫`. -/
theorem scalSec_eigen {n : ℕ} {Y : Poly3} (hY : Y ∈ H n) (v : OSec) :
    ⟪complexFibreLineL2SmoothDbar OX OP OH OA (scalSec Y),
        complexFibreLineL2SmoothDbar OX OP OH OA v⟫_ℂ =
      (((n : ℝ) * (n + 1) / 4 : ℝ) : ℂ) * ⟪complexFibreLineL2Embedding OX OP OA OH (scalSec Y),
        complexFibreLineL2Embedding OX OP OA OH v⟫_ℂ := by
  refine eigen_pairing OX oidx oidx_inj ox_chart OP oN oidx_N OA OH oS oidx_S 1 0
    (fun z hz => ox_coeff hz) one_ne_zero zero_le_one _ _ ?_ v
  intro z
  set S := complexFibreLineEnergySectionEquiv OX OP OA OH (scalSec Y)
  have hcoef := coef_scalSec Y
  have hfun : (fun z => (OH.weight oN z : ℂ) * star (dbarc OX S oN z)) =
      fun z => star (localDbar (fun w => (FY Y w : ℂ)) z) := by
    funext w
    rw [dbarc_eq_localDbar OX oidx ox_chart S oN w, hcoef, oh_weight]
    simp
  have hd : ContDiff ℝ ∞ fun z => localDbar (fun w => (FY Y w : ℂ)) z :=
    contDiff_coeff_fderiv dbarCoefficient (contDiff_FYc Y)
  rw [hfun, localDbar_star (hd.differentiable (by simp) z), dz_localDbar_ofReal (contDiff_FY Y),
    hcoef, oa_weight, oh_weight]
  have hL := p1Laplacian_harmonic_ah hY z
  rw [← FY_eq_restr, p1Laplacian, show restr Y (stereoInv z) = FY Y z from restr_eq_evalE _ _] at hL
  have hρ : roundDensity dAh z = roundWeight z := by
    rw [roundDensity, dAh, Real.exp_zero, one_mul, roundWeight]
  rw [hρ] at hL
  have hw : roundWeight z ≠ 0 := (roundWeight_pos z).ne'
  have hΔ : Δ (FY Y) z = -(roundWeight z * (originalSphereScalarEigenvalue n * FY Y z)) := by
    field_simp at hL; linear_combination -hL
  have hst : star (((Δ (FY Y) z : ℝ) : ℂ) / 4) = ((Δ (FY Y) z : ℝ) : ℂ) / 4 := by
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal, map_ofNat]
  rw [hst, hΔ]
  simp only [Complex.star_def, Complex.conj_ofReal, originalSphereScalarEigenvalue]
  push_cast
  ring

/-! ### The classical space `L²(ℂ, 4/w² dA)` -/

/-- Density of the round area. -/
def densO (z : ℂ) : ℝ≥0 := Real.toNNReal (roundWeight z)

theorem densO_coe (z : ℂ) : (densO z : ℝ) = roundWeight z :=
  Real.coe_toNNReal _ (roundWeight_pos z).le

theorem measurable_densO : Measurable densO :=
  (continuous_real_toNNReal.comp contDiff_roundWeight.continuous).measurable

/-- `µ_ah` in the chart. -/
def muO : Measure ℂ := volume.withDensity fun z => (densO z : ℝ≥0∞)

/-- `L²(O)`. -/
abbrev L2O := Lp ℂ 2 muO

theorem integral_muO (f : ℂ → ℂ) : ∫ z, f z ∂muO = ∫ z, ((roundWeight z : ℝ) : ℂ) * f z := by
  rw [muO, integral_withDensity_eq_integral_smul measurable_densO]
  congr 1; funext z
  rw [NNReal.smul_def, densO_coe, Complex.real_smul]

theorem integrable_muO_iff (f : ℂ → ℂ) :
    Integrable f muO ↔ Integrable (fun z => ((roundWeight z : ℝ) : ℂ) * f z) := by
  rw [muO, integrable_withDensity_iff_integrable_smul measurable_densO]
  refine integrable_congr (ae_of_all _ fun z => ?_)
  simp only [NNReal.smul_def, densO_coe, Complex.real_smul]

theorem ae_muO_iff {f g : ℂ → ℂ} : f =ᵐ[muO] g ↔ f =ᵐ[volume] g :=
  withDensity_ae_eq measurable_densO.coe_nnreal_ennreal.aemeasurable
    (ae_of_all _ fun z => by
      simp only [ne_eq, ENNReal.coe_eq_zero]
      rw [← NNReal.coe_eq_zero, densO_coe]; exact (roundWeight_pos z).ne')

theorem inner_toLpO {f g : ℂ → ℂ} (hf : MemLp f 2 muO) (hg : MemLp g 2 muO) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ z, conj (f z) * g z ∂muO := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
  rw [h1, h2]; simp [mul_comm]

theorem inner_toLpO_left {f : ℂ → ℂ} (hf : MemLp f 2 muO) (g : L2O) :
    ⟪hf.toLp f, g⟫_ℂ = ∫ z, conj (f z) * g z ∂muO := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z h1
  rw [h1]; simp [mul_comm]

theorem oa_mul_oh (i : OX.ι) (z : ℂ) : OA.weight i z * OH.weight i z = roundWeight z := by
  rw [oa_weight, oh_weight, mul_one]

theorem memLp_PhiO (s : OSec) :
    MemLp (coef OX (complexFibreLineEnergySectionEquiv OX OP OA OH s) oN) 2 muO := by
  set f := coef OX (complexFibreLineEnergySectionEquiv OX OP OA OH s) oN
  have hc : Continuous f := (coef_contDiff OX oidx ox_chart _ oN).continuous
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable, muO,
    integrable_withDensity_iff_integrable_smul measurable_densO]
  have hi := (integrable_inner_density OX oidx oidx_inj ox_chart oN oidx_N OA OH OP
    (complexFibreLineEnergySectionEquiv OX OP OA OH s)
    (complexFibreLineEnergySectionEquiv OX OP OA OH s)).norm
  refine hi.congr (ae_of_all _ fun z => ?_)
  simp only
  rw [NNReal.smul_def, densO_coe, smul_eq_mul, oa_mul_oh, norm_mul, norm_mul,
    Complex.norm_real, norm_star, Real.norm_eq_abs, abs_of_nonneg (roundWeight_pos z).le]
  ring

/-- `Φ s = coef s ∈ L2O`, as a linear map. -/
def PhiOL : OSec →ₗ[ℂ] L2O where
  toFun s := (memLp_PhiO s).toLp _
  map_add' s t := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    simp only [coef, map_add, Pi.add_apply]
    exact complexFibreOriginalLineCoefficient_add OX _ _ oN z
  map_smul' c s := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    simp only [coef, map_smul, Pi.smul_apply, smul_eq_mul]
    exact complexFibreOriginalLineCoefficient_smul OX _ _ oN z

theorem PhiOL_apply (s : OSec) : PhiOL s = (memLp_PhiO s).toLp _ := rfl

theorem inner_PhiOL (s t : OSec) :
    ⟪PhiOL s, PhiOL t⟫_ℂ = ⟪complexFibreLineL2Embedding OX OP OA OH s,
      complexFibreLineL2Embedding OX OP OA OH t⟫_ℂ := by
  rw [PhiOL_apply, PhiOL_apply, inner_toLpO, integral_muO,
    inner_emb OX oidx oidx_inj ox_chart OP oN oidx_N OA OH]
  congr 1; funext z
  rw [oa_mul_oh, Complex.star_def]

/-! ### The eigenspaces `V_n` and their dimension -/

/-- A real basis of `H n`. -/
def bH (n : ℕ) : Module.Basis (Fin (2 * n + 1)) ℝ (H n) :=
  Module.finBasisOfFinrankEq ℝ (H n) (finrank_H n)

/-- The sections of the basis harmonics. -/
def secFam (n : ℕ) (j : Fin (2 * n + 1)) : OSec := scalSec ((bH n j : H n) : Poly3)

/-- The eigenspace `V_n = span_ℂ {Y ∘ σ⁻¹ : Y ∈ H n}` among smooth sections. -/
def Vsec (n : ℕ) : Submodule ℂ OSec := Submodule.span ℂ (Set.range (secFam n))

theorem FY_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (Y : ι → Poly3) (z : ℂ) :
    FY (∑ j ∈ s, a j • Y j) z = ∑ j ∈ s, a j * FY (Y j) z := by
  simp only [FY, evalE, map_sum, smul_eval]

theorem reflP_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (Y : ι → Poly3) :
    reflP (∑ j ∈ s, a j • Y j) = ∑ j ∈ s, a j • reflP (Y j) := by
  simp only [reflP, map_sum, map_smul]

/-- The coefficient in chart `i`, as a linear map on sections. -/
def coefLin (i : OX.ι) : OSec →ₗ[ℂ] (ℂ → ℂ) where
  toFun s := coef OX (complexFibreLineEnergySectionEquiv OX OP OA OH s) i
  map_add' s t := by
    funext z; simp only [coef, map_add, Pi.add_apply]
    exact complexFibreOriginalLineCoefficient_add OX _ _ i z
  map_smul' c s := by
    funext z; simp only [coef, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact complexFibreOriginalLineCoefficient_smul OX _ _ i z

theorem real_comb_zero (n : ℕ) (a : Fin (2 * n + 1) → ℝ)
    (h1 : ∀ z, ∑ j, a j * FY ((bH n j : H n) : Poly3) z = 0)
    (h2 : ∑ j, a j * FY (reflP ((bH n j : H n) : Poly3)) 0 = 0) : ∀ j, a j = 0 := by
  set Q : Poly3 := ∑ j, a j • ((bH n j : H n) : Poly3)
  have hQ : Q ∈ P n := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (H_le_P n (bH n j).2)
  have hr : restr Q = 0 := restr_eq_zero_of_FY (fun z => by rw [FY_sum]; exact h1 z)
    (by rw [reflP_sum, FY_sum]; exact h2)
  have hQ0 : Q = 0 := eq_zero_of_restr_eq_zero hQ hr
  have hs : ∑ j, a j • bH n j = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa [Q] using hQ0
  exact (Fintype.linearIndependent_iff.mp (bH n).linearIndependent) a hs

theorem secFam_linearIndependent (n : ℕ) : LinearIndependent ℂ (secFam n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hN : ∀ z, ∑ j, g j * (FY ((bH n j : H n) : Poly3) z : ℂ) = 0 := by
    intro z
    have := congrFun (congrArg (coefLin oN) hg) z
    simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this
    simpa only [coefLin, LinearMap.coe_mk, AddHom.coe_mk, secFam, coef_scalSec_apply] using this
  have hS : ∑ j, g j * (FY (reflP ((bH n j : H n) : Poly3)) 0 : ℂ) = 0 := by
    have := congrFun (congrArg (coefLin oS) hg) 0
    simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this
    simpa only [coefLin, LinearMap.coe_mk, AddHom.coe_mk, secFam, coefS_scalSec] using this
  have hre := real_comb_zero n (fun j => (g j).re)
    (fun z => by
      have := congrArg Complex.re (hN z)
      simpa [Complex.re_sum, Complex.mul_re] using this)
    (by
      have := congrArg Complex.re hS
      simpa [Complex.re_sum, Complex.mul_re] using this)
  have him := real_comb_zero n (fun j => (g j).im)
    (fun z => by
      have := congrArg Complex.im (hN z)
      simpa [Complex.im_sum, Complex.mul_im] using this)
    (by
      have := congrArg Complex.im hS
      simpa [Complex.im_sum, Complex.mul_im] using this)
  intro j
  exact Complex.ext (hre j) (him j)

theorem finrank_Vsec (n : ℕ) : Module.finrank ℂ (Vsec n) = 2 * n + 1 := by
  rw [Vsec, finrank_span_eq_card (secFam_linearIndependent n), Fintype.card_fin]

instance (n : ℕ) : FiniteDimensional ℂ (Vsec n) :=
  Module.finite_of_finrank_pos (by rw [finrank_Vsec]; omega)

/-! ### Resolvent eigenvectors and the orthonormal family -/

/-- The resolvent eigenvalue `(1 + n(n+1)/4)⁻¹`. -/
def muEig (n : ℕ) : ℝ := (1 + (n : ℝ) * (n + 1) / 4)⁻¹

theorem muEig_injective : Function.Injective muEig := by
  intro m n h
  unfold muEig at h
  have h1 := inv_injective h
  have h2 : (m : ℝ) * (m + 1) = n * (n + 1) := by linarith
  exact natEigen_injective h2

theorem resolvent_scalSec {n : ℕ} {Y : Poly3} (hY : Y ∈ H n) :
    complexFibreIntegratedWeakResolvent OX OP OA OH (complexFibreLineL2Embedding OX OP OA OH (scalSec Y)) =
      ((muEig n : ℝ) : ℂ) • complexFibreLineL2Embedding OX OP OA OH (scalSec Y) := by
  have h := TorusSpectrum.resolvent_smooth_eigen OX OP OA OH (scalSec Y)
    (lam := (n : ℝ) * (n + 1) / 4) (by positivity) (scalSec_eigen hY)
  simpa [muEig] using h

theorem resolvent_Vsec {n : ℕ} {s : OSec} (hs : s ∈ Vsec n) :
    complexFibreIntegratedWeakResolvent OX OP OA OH (complexFibreLineL2Embedding OX OP OA OH s) =
      ((muEig n : ℝ) : ℂ) • complexFibreLineL2Embedding OX OP OA OH s := by
  have hle : Vsec n ≤ (Module.End.eigenspace
      (complexFibreIntegratedWeakResolvent OX OP OA OH).toLinearMap ((muEig n : ℝ) : ℂ)).comap
        (complexFibreLineL2Embedding OX OP OA OH).toLinearMap := by
    rw [Vsec, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Module.End.mem_eigenspace_iff]
    exact resolvent_scalSec (bH n j).2
  have h := hle hs
  rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff] at h
  exact h

theorem inner_eq_zero_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) {u v : E} {a b : ℝ}
    (hu : T u = (a : ℂ) • u) (hv : T v = (b : ℂ) • v) (hab : a ≠ b) : ⟪u, v⟫_ℂ = 0 := by
  have h1 : ⟪T u, v⟫_ℂ = (a : ℂ) * ⟪u, v⟫_ℂ := by
    rw [hu, inner_smul_left, Complex.conj_ofReal]
  have h2 : ⟪T u, v⟫_ℂ = (b : ℂ) * ⟪u, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq, hv, inner_smul_right]
  have h3 : ((a : ℂ) - b) * ⟪u, v⟫_ℂ = 0 := by rw [sub_mul, ← h1, ← h2, sub_self]
  have hab' : (a : ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  exact (mul_eq_zero.mp h3).resolve_left hab'

/-- An orthonormal basis of each `V_n`. -/
def onbV (n : ℕ) : OrthonormalBasis (Fin (2 * n + 1)) ℂ (Vsec n) :=
  (stdOrthonormalBasis ℂ (Vsec n)).reindex (finCongr (finrank_Vsec n))

/-- The collected family of sections. -/
def sigO (x : Σ n : ℕ, Fin (2 * n + 1)) : OSec := (onbV x.1 x.2 : Vsec x.1)

theorem sigO_mem (x : Σ n : ℕ, Fin (2 * n + 1)) : sigO x ∈ Vsec x.1 := (onbV x.1 x.2).2

theorem sigO_orthonormal :
    Orthonormal ℂ fun x => complexFibreLineL2Embedding OX OP OA OH (sigO x) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨n, i⟩ ⟨m, j⟩
  by_cases hnm : n = m
  · subst hnm
    rw [LinearIsometry.inner_map_map]
    have h := orthonormal_iff_ite.mp (onbV n).orthonormal i j
    simp only [sigO]
    rw [← Submodule.coe_inner, h]
    simp [Sigma.mk.inj_iff]
  · rw [if_neg (fun h => hnm (congrArg Sigma.fst h))]
    exact inner_eq_zero_of_eigen _ (complexFibreIntegratedWeakResolvent_isSelfAdjoint OX OP OA OH)
      (resolvent_Vsec (sigO_mem ⟨n, i⟩)) (resolvent_Vsec (sigO_mem ⟨m, j⟩))
      (fun h => hnm (muEig_injective h))

/-! ### Completeness in `L²(ℂ, 4/w² dA)` -/

theorem FY_one (z : ℂ) : FY (C 1) z = 1 := by simp [FY, evalE]

theorem PhiOL_orth_Vsec (h : L2O) (horth : ∀ x, ⟪PhiOL (sigO x), h⟫_ℂ = 0) (n : ℕ) {s : OSec}
    (hs : s ∈ Vsec n) : ⟪PhiOL s, h⟫_ℂ = 0 := by
  set v : Vsec n := ⟨s, hs⟩
  have e : s = ∑ i, ⟪onbV n i, v⟫_ℂ • sigO ⟨n, i⟩ := by
    have := congrArg Subtype.val ((onbV n).sum_repr' v)
    simpa [Submodule.coe_sum, sigO] using this.symm
  rw [e, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, inner_smul_left, horth, mul_zero]

theorem integral_FY_mul_eq_zero (h : L2O) (horth : ∀ x, ⟪PhiOL (sigO x), h⟫_ℂ = 0) (n : ℕ)
    (j : Fin (2 * n + 1)) :
    ∫ z, ((FY ((bH n j : H n) : Poly3) z : ℝ) : ℂ) * h z ∂muO = 0 := by
  have h0 := PhiOL_orth_Vsec h horth n (Submodule.subset_span ⟨j, rfl⟩ : secFam n j ∈ Vsec n)
  rw [PhiOL_apply, inner_toLpO_left] at h0
  rw [← h0]
  congr 1; funext z
  rw [secFam, coef_scalSec_apply, Complex.conj_ofReal]

/-- **Density**: an element of `L²(O)` orthogonal to every `V_n` vanishes (Stone–Weierstrass on
`S²`, as in `ForwardSphereSpinL2.eq_zero_of_orthogonal_sections`). -/
theorem eq_zero_of_orthogonal_Vsec (h : L2O) (horth : ∀ x, ⟪PhiOL (sigO x), h⟫_ℂ = 0) :
    h = 0 := by
  have hF : Integrable (h : ℂ → ℂ) muO := by
    have := L2.integrable_inner (𝕜 := ℂ) (PhiOL (scalSec (C 1))) h
    refine this.congr ?_
    filter_upwards [(memLp_PhiO (scalSec (C 1))).coeFn_toLp] with z hz
    rw [PhiOL_apply, hz, coef_scalSec_apply, FY_one]
    simp
  have hcont : ∀ c : C(S2, ℝ), Continuous fun z => ((c (stereoInv z) : ℝ) : ℂ) :=
    fun c => Complex.continuous_ofReal.comp
      (c.continuous.comp ArithCoh.Jorgenson.ForwardSphere.SpinL2.continuous_stereoInv)
  have hint : ∀ c : C(S2, ℝ),
      Integrable (fun z => ((c (stereoInv z) : ℝ) : ℂ) * h z) muO := fun c =>
    hF.bdd_mul (c := ‖c‖) (hcont c).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Complex.norm_real]; exact c.norm_coe_le_norm _)
  let Λ : C(S2, ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun c => ∫ z, ((c (stereoInv z) : ℝ) : ℂ) * h z ∂muO
      map_add' := fun c d => by
        rw [← integral_add (hint c) (hint d)]
        congr 1; funext z; simp [add_mul]
      map_smul' := fun r c => by
        rw [RingHom.id_apply, Complex.real_smul, ← integral_const_mul]
        congr 1; funext z; simp [mul_assoc] }
  have hbound : ∀ c, ‖Λ c‖ ≤ (∫ z, ‖h z‖ ∂muO) * ‖c‖ := fun c => by
    refine (norm_integral_le_of_norm_le (hF.norm.const_mul ‖c‖)
      (ae_of_all _ fun z => ?_)).trans (by rw [integral_const_mul, mul_comm])
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm _) (norm_nonneg _)
  let Λc := Λ.mkContinuous _ hbound
  have hH : ∀ n, (H n).map restr.toLinearMap ≤ LinearMap.ker Λ := by
    intro n
    rw [Submodule.map_le_iff_le_comap]
    intro Y hY
    have hb : (Λ.comp restr.toLinearMap).comp (H n).subtype = 0 := by
      refine (bH n).ext fun j => ?_
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply]
      change ∫ z, ((restr ((bH n j : H n) : Poly3) (stereoInv z) : ℝ) : ℂ) * h z ∂muO = 0
      rw [← integral_FY_mul_eq_zero h horth n j]
      congr 1; funext z; rw [restr_eq_evalE]; rfl
    have := congrArg (fun L => L ⟨Y, hY⟩) hb
    simpa using this
  have hspan : harmonicSpan ≤ LinearMap.ker Λ := iSup_le hH
  have hall : ∀ c, Λc c = 0 := by
    have := Continuous.ext_on harmonicSpan_dense Λc.continuous continuous_const (fun c hc => by
      have := hspan hc
      rw [LinearMap.mem_ker] at this
      exact this)
    exact fun c => congrFun this c
  set G : ℂ → ℂ := fun z => ((roundWeight z : ℝ) : ℂ) * h z
  have hG : Integrable G := (integrable_muO_iff _).mp hF
  have hG0 : ∀ᵐ z ∂volume, G z = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hG.locallyIntegrable fun g hg hgc => ?_
    have h1 := hall (ArithCoh.Jorgenson.ForwardSphere.SpinL2.patchC hg.continuous hgc)
    have h2 : Λc (ArithCoh.Jorgenson.ForwardSphere.SpinL2.patchC hg.continuous hgc) =
        ∫ z, ((g z : ℝ) : ℂ) * h z ∂muO := by
      change Λ (ArithCoh.Jorgenson.ForwardSphere.SpinL2.patchC hg.continuous hgc) = _
      simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, ArithCoh.Jorgenson.ForwardSphere.SpinL2.patchC,
        ContinuousMap.coe_mk, ArithCoh.Jorgenson.ForwardSphere.SpinL2.patch_stereoInv]
    rw [h2, integral_muO] at h1
    rw [← h1]
    congr 1; funext z
    simp only [G, Complex.real_smul]; ring
  have hh : (h : ℂ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hG0] with z hz
    simp only [G, mul_eq_zero, Complex.ofReal_eq_zero] at hz
    rcases hz with h4 | h4
    · exact absurd h4 (roundWeight_pos z).ne'
    · exact h4
  rw [Lp.eq_zero_iff_ae_eq_zero, ae_muO_iff]
  exact hh

/-! ### The Hilbert basis and the spectrum -/

/-- **The Hilbert basis of AtlasPort's `L²(O)`** made of spherical harmonics. -/
def p1ScalarBasis : HilbertBasis (Σ n : ℕ, Fin (2 * n + 1)) ℂ (ComplexFibreLineL2 OX OP OA OH) :=
  HilbertBasis.mk sigO_orthonormal
    (closure_span_transfer (complexFibreLineL2Embedding OX OP OA OH)
      (complexFibreLineL2Embedding_denseRange OX OP OA OH) PhiOL inner_PhiOL sigO
      sigO_orthonormal eq_zero_of_orthogonal_Vsec).ge

theorem coe_p1ScalarBasis :
    ⇑p1ScalarBasis = fun x => complexFibreLineL2Embedding OX OP OA OH (sigO x) :=
  HilbertBasis.coe_mk _ _

/-- The eigenvalue `n(n+1)` of `4 ∂̄*∂̄ = Δ_O` on `V_n`. -/
def nuO (x : Σ n : ℕ, Fin (2 * n + 1)) : ℝ := (x.1 : ℝ) * (x.1 + 1)

theorem resolvent_p1ScalarBasis (x : Σ n : ℕ, Fin (2 * n + 1)) :
    complexFibreIntegratedWeakResolvent OX OP OA OH (p1ScalarBasis x) =
      (((1 + nuO x / 4)⁻¹ : ℝ) : ℂ) • p1ScalarBasis x := by
  rw [coe_p1ScalarBasis]
  exact resolvent_Vsec (sigO_mem x)

theorem nuO_ne_zero {x : Σ n : ℕ, Fin (2 * n + 1)} (h : nuO x ≠ 0) : x.1 ≠ 0 := by
  intro h0; apply h; simp [nuO, h0]

/-- The positive part of `Σ n, Fin (2n+1)` is `Σ m, Fin (2m+3)` (`n = m + 1`). -/
def positiveScalarEquiv :
    ArithCoh.Jorgenson.ForwardHeatZeta.PositiveIndex nuO ≃ SphereScalarIndex where
  toFun k := ⟨k.1.1 - 1, Fin.cast (by have := nuO_ne_zero k.2; omega) k.1.2⟩
  invFun p := ⟨⟨p.1 + 1, Fin.cast (by omega) p.2⟩, by
    show ((p.1 + 1 : ℕ) : ℝ) * (((p.1 + 1 : ℕ) : ℝ) + 1) ≠ 0
    positivity⟩
  left_inv k := by
    rcases k with ⟨⟨_ | m, j⟩, hk⟩
    · exact absurd rfl (nuO_ne_zero hk)
    · rfl
  right_inv p := rfl

theorem nuO_positiveScalarEquiv (k : ArithCoh.Jorgenson.ForwardHeatZeta.PositiveIndex nuO) :
    nuO k.val = sphereScalarEigenvalue (positiveScalarEquiv k) := by
  rcases k with ⟨⟨_ | m, j⟩, hk⟩
  · exact absurd rfl (nuO_ne_zero hk)
  · show ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) =
      (((m + 1 - 1 : ℕ) : ℝ) + 1) * (((m + 1 - 1 : ℕ) : ℝ) + 2)
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- **`P1ScalarSpectrumIdentification`, proved.** -/
theorem p1ScalarSpectrumIdentification : P1ScalarSpectrumIdentification := by
  obtain ⟨e, he⟩ := TorusSpectrum.positiveSpectrumMatch_of_hilbertBasis OX OP OA OH p1ScalarBasis
    nuO (by norm_num : (0 : ℝ) < 4) resolvent_p1ScalarBasis
  refine ⟨e.trans positiveScalarEquiv, fun i => ?_⟩
  rw [he i, Equiv.trans_apply]
  exact nuO_positiveScalarEquiv (e i)

end ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum
