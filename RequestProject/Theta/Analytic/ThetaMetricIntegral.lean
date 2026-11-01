module

public import RequestProject.Theta.Analytic.ThetaMetric
public import RequestProject.Theta.Analytic.ThetaParseval
public import RequestProject.Theta.Analytic.MatrixGaussian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Measure

/-!
# The `L²`-normalisation of the theta metric (roadmap row D02, second half)

Faltings p. 401: `∫_{Jac} ‖1‖² = 2^{-g/2}`, for the Haar measure of total mass `1`.

We use the real coordinates `(x, t) ∈ (0,1]^ι × (0,1]^ι ↦ x + Ω t` of a fundamental domain of
`ℤ^ι + Ωℤ^ι`, with the product of the unit-cube measures (total mass `1`):

* `integral_thetaNorm_sq`:
  `∫_{(0,1]^ι × (0,1]^ι} ‖1‖(x + Ωt)² d(x, t) = 2^{-g/2}`;
* `integral_thetaNormJac_sq`: the same on `Jac Ω` for `jacMeasure Ω`, the pushforward of that
  product measure along `(x, t) ↦ [x + Ωt]`. (That `jacMeasure Ω` is translation invariant, i.e.
  is *the* normalised Haar measure, is classical and is not formalised here.)

Proof: Parseval in `x` (`integral_norm_sq_riemannTheta_cube`) gives
`∫_x ‖1‖² = √det Y · Σ_n exp(-2π (n+t)ᵀY(n+t))`; the cube translates `n + (0,1]^ι` tile `ℝ^ι`
(`integral_cube_tsum_translate`); and `∫_{ℝ^ι} exp(-2π uᵀYu) du = 2^{-g/2}/√det Y`
(`integral_exp_neg_two_pi_quad`).
-/

@[expose] public noncomputable section

open Complex Matrix MeasureTheory Set
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Tiling `ℝ^ι` by integer translates of the unit cube -/

/-- The translate `n + (0,1]^ι`. -/
def cubeTranslate (n : ι → ℤ) : Set (ι → ℝ) := univ.pi fun i => Ioc (n i : ℝ) (n i + 1)

theorem cubeMeasure_eq_restrict :
    cubeMeasure ι = volume.restrict (univ.pi fun _ : ι => Ioc (0 : ℝ) 1) := by
  rw [cubeMeasure, volume_pi, Measure.restrict_pi_pi]

theorem measurableSet_cubeTranslate (n : ι → ℤ) : MeasurableSet (cubeTranslate n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem pairwise_disjoint_cubeTranslate :
    Pairwise (Function.onFun Disjoint (cubeTranslate (ι := ι))) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  intro u hn hm
  apply hnm
  funext i
  have h1 := hn i (mem_univ i)
  have h2 := hm i (mem_univ i)
  have a1 : (n i : ℝ) < m i + 1 := h1.1.trans_le h2.2
  have a2 : (m i : ℝ) < n i + 1 := h2.1.trans_le h1.2
  have b1 : n i < m i + 1 := by exact_mod_cast a1
  have b2 : m i < n i + 1 := by exact_mod_cast a2
  omega

theorem iUnion_cubeTranslate : ⋃ n, cubeTranslate (ι := ι) n = univ := by
  refine eq_univ_of_forall fun u => mem_iUnion.2 ⟨fun i => ⌈u i⌉ - 1, fun i _ => ?_⟩
  push_cast
  constructor
  · linarith [Int.ceil_lt_add_one (u i)]
  · linarith [Int.le_ceil (u i)]

theorem preimage_cubeTranslate (n : ι → ℤ) :
    (fun t => intRVec n + t) ⁻¹' cubeTranslate n = univ.pi fun _ : ι => Ioc (0 : ℝ) 1 := by
  ext t
  simp only [cubeTranslate, mem_preimage, mem_pi, mem_univ, true_implies, mem_Ioc, Pi.add_apply,
    intRVec]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem setIntegral_cubeTranslate (g : (ι → ℝ) → ℝ) (n : ι → ℤ) :
    ∫ u in cubeTranslate n, g u = ∫ t, g (intRVec n + t) ∂(cubeMeasure ι) := by
  rw [cubeMeasure_eq_restrict, ← preimage_cubeTranslate n]
  exact ((measurePreserving_add_left volume (intRVec n)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft (intRVec n)).measurableEmbedding g (cubeTranslate n)).symm

/-- **Unfolding**: `∫_{(0,1]^ι} Σ_n g(n + t) dt = ∫_{ℝ^ι} g` for continuous, bounded,
non-negative, integrable `g`. -/
theorem integral_cube_tsum_translate {g : (ι → ℝ) → ℝ} (hg : Integrable g) (hc : Continuous g)
    (h0 : ∀ u, 0 ≤ g u) {C : ℝ} (hC : ∀ u, g u ≤ C) :
    ∫ t, ∑' n : ι → ℤ, g (intRVec n + t) ∂(cubeMeasure ι) = ∫ u, g u := by
  haveI := isProbabilityMeasure_cubeMeasure (ι := ι)
  have hsum := hasSum_integral_iUnion (μ := volume) (f := g) measurableSet_cubeTranslate
    pairwise_disjoint_cubeTranslate (by rw [iUnion_cubeTranslate]; exact hg.integrableOn)
  rw [iUnion_cubeTranslate, Measure.restrict_univ] at hsum
  simp_rw [setIntegral_cubeTranslate] at hsum
  have hint : ∀ n : ι → ℤ, Integrable (fun t => g (intRVec n + t)) (cubeMeasure ι) := fun n =>
    (integrable_const C).mono' (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact hC _)
  have hnorm : (fun n : ι → ℤ => ∫ t, ‖g (intRVec n + t)‖ ∂(cubeMeasure ι)) =
      fun n => ∫ t, g (intRVec n + t) ∂(cubeMeasure ι) := by
    funext n
    congr 1
    funext t
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
  rw [← integral_tsum_of_summable_integral_norm hint (by rw [hnorm]; exact hsum.summable),
    hsum.tsum_eq]

/-! ### The slice integral -/

/-- The Gaussian `exp(-2π uᵀ(Im Ω)u)`. -/
def thetaGauss (Ω : Matrix ι ι ℂ) (u : ι → ℝ) : ℝ := Real.exp (-(2 * π) * (u ⬝ᵥ (imMat Ω *ᵥ u)))

theorem dot_mulVec_comm {Y : Matrix ι ι ℝ} (hY : Yᵀ = Y) (a b : ι → ℝ) :
    a ⬝ᵥ (Y *ᵥ b) = b ⬝ᵥ (Y *ᵥ a) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hY, dotProduct_comm]

theorem imVec_mulVec_realVec (Ω : Matrix ι ι ℂ) (t : ι → ℝ) :
    imVec (Ω *ᵥ realVec t) = imMat Ω *ᵥ t := by
  funext k
  simp [imVec, realVec, mulVec, dotProduct, Complex.im_sum, Complex.mul_im]

theorem imVec_realVec_add (x : ι → ℝ) (w : ι → ℂ) : imVec (realVec x + w) = imVec w := by
  funext k
  simp [imVec, realVec]

theorem thetaWeight_coord {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) (x t : ι → ℝ) :
    thetaWeight Ω (realVec x + Ω *ᵥ realVec t) = t ⬝ᵥ (imMat Ω *ᵥ t) := by
  rw [thetaWeight, imVec_realVec_add, imVec_mulVec_realVec, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_det_imMat hΩ.2), one_mulVec, dotProduct_comm]

theorem norm_sq_thetaTerm_coord {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) (t : ι → ℝ)
    (n : ι → ℤ) :
    ‖thetaTerm Ω (Ω *ᵥ realVec t) n‖ ^ 2 =
      thetaGauss Ω (intRVec n + t) * Real.exp (2 * π * (t ⬝ᵥ (imMat Ω *ᵥ t))) := by
  have hY := imMat_transpose hΩ.1
  rw [norm_thetaTerm, thetaGauss, ← Real.exp_add, sq, ← Real.exp_add]
  congr 1
  have hlin : ∑ i, (n i : ℝ) * ((Ω *ᵥ realVec t) i).im = intRVec n ⬝ᵥ (imMat Ω *ᵥ t) := by
    rw [← imVec_mulVec_realVec]; rfl
  have hq : realQuad (Ω.map Complex.im) (fun i => (n i : ℝ)) =
      intRVec n ⬝ᵥ (imMat Ω *ᵥ intRVec n) := by
    rw [realQuad_eq_dotProduct]; rfl
  rw [hlin, hq, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dot_mulVec_comm hY t (intRVec n)]
  ring

theorem thetaNorm_sq_eq (Ω : Matrix ι ι ℂ) (hd : 0 ≤ (imMat Ω).det) (z : ι → ℂ) :
    thetaNorm Ω z ^ 2 =
      Real.sqrt (imMat Ω).det * Real.exp (-(2 * π) * thetaWeight Ω z) *
        ‖riemannTheta Ω z‖ ^ 2 := by
  have h4 : ((imMat Ω).det ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (imMat Ω).det := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd]
    norm_num
  have he : Real.exp (-π * thetaWeight Ω z) ^ 2 = Real.exp (-(2 * π) * thetaWeight Ω z) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [thetaNorm, mul_pow, mul_pow, h4, he]

/-- The `x`-integral of `‖1‖²` on the slice `t`: `√det Y · Σ_n exp(-2π (n+t)ᵀY(n+t))`. -/
theorem integral_thetaNorm_sq_slice {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) (t : ι → ℝ) :
    ∫ x, thetaNorm Ω (realVec x + Ω *ᵥ realVec t) ^ 2 ∂(cubeMeasure ι) =
      Real.sqrt (imMat Ω).det * ∑' n, thetaGauss Ω (intRVec n + t) := by
  have hd : 0 ≤ (imMat Ω).det := hΩ.2.det_pos.le
  simp_rw [thetaNorm_sq_eq Ω hd, thetaWeight_coord hΩ]
  rw [integral_const_mul, integral_norm_sq_riemannTheta_cube hΩ.2]
  simp_rw [norm_sq_thetaTerm_coord hΩ t]
  rw [tsum_mul_right, mul_assoc, mul_comm (∑' n, _), ← mul_assoc (Real.exp _), ← Real.exp_add]
  simp

/-! ### The normalisation -/

theorem continuous_thetaGauss (Ω : Matrix ι ι ℂ) : Continuous (thetaGauss Ω) := by
  unfold thetaGauss
  exact Real.continuous_exp.comp (continuous_const.mul
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))

theorem thetaGauss_le_one {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) (u : ι → ℝ) :
    thetaGauss Ω u ≤ 1 := by
  rw [thetaGauss, Real.exp_le_one_iff]
  have := hΩ.2.posSemidef.dotProduct_mulVec_nonneg u
  simp only [star_trivial] at this
  nlinarith [Real.pi_pos]

/-- **D02: `∫_{Jac} ‖1‖² = 2^{-g/2}`**, in the coordinates `x + Ωt`, `(x, t) ∈ (0,1]^ι × (0,1]^ι`. -/
theorem integral_thetaNorm_sq {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) :
    ∫ p : (ι → ℝ) × (ι → ℝ), thetaNorm Ω (realVec p.1 + Ω *ᵥ realVec p.2) ^ 2
      ∂((cubeMeasure ι).prod (cubeMeasure ι)) = (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) := by
  haveI := isProbabilityMeasure_cubeMeasure (ι := ι)
  haveI : Fact (IsSiegel Ω) := ⟨hΩ⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_thetaNormJac Ω).continuousOn
  have hcont : Continuous fun p : (ι → ℝ) × (ι → ℝ) =>
      thetaNorm Ω (realVec p.1 + Ω *ᵥ realVec p.2) ^ 2 := by
    refine ((continuous_thetaNorm hΩ.2).comp ?_).pow 2
    exact (continuous_pi fun i => Complex.continuous_ofReal.comp
      ((continuous_apply i).comp continuous_fst)).add (continuous_const.matrix_mulVec
      (continuous_pi fun i => Complex.continuous_ofReal.comp
        ((continuous_apply i).comp continuous_snd)))
  have hF : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      thetaNorm Ω (realVec p.1 + Ω *ᵥ realVec p.2) ^ 2)
      ((cubeMeasure ι).prod (cubeMeasure ι)) :=
    (integrable_const (C ^ 2)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => by
      have h := hC (Jac.mk Ω (realVec p.1 + Ω *ᵥ realVec p.2)) (mem_univ _)
      rw [thetaNormJac_mk] at h
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [integral_prod_symm _ hF]
  simp only
  simp_rw [integral_thetaNorm_sq_slice hΩ]
  rw [integral_const_mul, integral_cube_tsum_translate (g := thetaGauss Ω)
    (integrable_exp_neg_quad hΩ.2 (by positivity : (0 : ℝ) < 2 * π))
    (continuous_thetaGauss Ω) (fun u => (Real.exp_pos _).le) (thetaGauss_le_one hΩ)]
  have hG : ∫ u, thetaGauss Ω u =
      Real.sqrt (1 / 2) ^ Fintype.card ι / Real.sqrt (imMat Ω).det :=
    integral_exp_neg_two_pi_quad hΩ.2
  rw [hG, sqrt_half_pow]
  have hs : 0 < Real.sqrt (imMat Ω).det := Real.sqrt_pos.2 hΩ.2.det_pos
  field_simp

/-- The pushforward of the fundamental-domain measure to `Jac Ω` along `(x, t) ↦ [x + Ωt]`. -/
def jacMeasure (Ω : Matrix ι ι ℂ) : Measure (Jac Ω) :=
  Measure.map (fun p : (ι → ℝ) × (ι → ℝ) => Jac.mk Ω (realVec p.1 + Ω *ᵥ realVec p.2))
    ((cubeMeasure ι).prod (cubeMeasure ι))

/-- **D02 on the Jacobian**: `∫_{Jac Ω} ‖1‖² d(jacMeasure Ω) = 2^{-g/2}`. -/
theorem integral_thetaNormJac_sq (Ω : Matrix ι ι ℂ) [hΩ : Fact (IsSiegel Ω)] :
    ∫ x, thetaNormJac Ω x ^ 2 ∂(jacMeasure Ω) = (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) := by
  have hmk : Continuous fun p : (ι → ℝ) × (ι → ℝ) =>
      Jac.mk Ω (realVec p.1 + Ω *ᵥ realVec p.2) :=
    (Jac.continuous_mk Ω).comp ((continuous_pi fun i => Complex.continuous_ofReal.comp
      ((continuous_apply i).comp continuous_fst)).add (continuous_const.matrix_mulVec
      (continuous_pi fun i => Complex.continuous_ofReal.comp
        ((continuous_apply i).comp continuous_snd))))
  rw [jacMeasure, integral_map hmk.aemeasurable
    ((continuous_thetaNormJac Ω).pow 2).aestronglyMeasurable]
  simp only [thetaNormJac_mk]
  exact integral_thetaNorm_sq hΩ.out

end ArithCoh.Theta
