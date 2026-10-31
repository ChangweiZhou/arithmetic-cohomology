module

public import RequestProject.Jorgenson.Degeneration.FayBaseTateKernels
public import RequestProject.Jorgenson.Degeneration.FayBaseTateRect
public import RequestProject.Jorgenson.Degeneration.FayFixedBPeriodData

/-!
# Fixed-base Fay data on the marked flat torus

* `firstKindData`: seed `dW` (A-period 1, residue 0);
* `thirdKindData`: seed `(2πi)⁻¹ (ζ(W-p₁) - ζ(W-p₂) - A) dW` (residues `±1/(2πi)`, A-period 0);
* `torusSeeds b hb : NormalizedSeedCollection (ι := Unit) …` — every field proved;
* `bilinear_identity`: `∫_B g - ib ∫_A g = 2πi (p₁ - p₂)` for `g = ζ(·-p₁) - ζ(·-p₂)`, by the
  rectangle Cauchy theorem and the explicit rectangle winding integral;
* `torusBPeriods b hb r hr hr1 : FixedBPeriodData (torusSeeds b hb) r hr hr1` — every field
  proved, including the exact Riemann-bilinear coupling;
* `oldPeriodMatrix_eq`: the old period matrix is `(ib)`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex intervalIntegral
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Fay

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.FayBaseTate

variable (b : ℝ) (hb : 0 < b)

/-! ### The first-kind seed `dW` -/

def oneDiff : Differential (extAtlas b hb) ℂ :=
  flatDifferential b hb (torusBase b hb).exterior_nonempty (fun _ => 1)
    (differentiableOn_const 1) (fun _ _ _ _ => rfl)

def firstKindRegular : Fin 2 → ℂ → ℂ := fun _ _ => (eps b : ℂ)

def firstKindData : FixedScalarKernelData (torusBase b hb) (torusBaseAtlas b hb)
    markedFirst markedSecond :=
  scalarData b hb (oneDiff b hb) 0 (firstKindRegular b) (fun _ => differentiableOn_const _)
    (fun x _ _ => by simp [oneDiff, firstKindRegular, chartScale])
    (fun x _ _ => by simp [oneDiff, firstKindRegular, chartScale])

/-! ### The third-kind seed -/

/-- `1/(2πi)`, in the exact form of `NormalizedSeedCollection.seedResidues`. -/
def resid : ℂ := 1 / (((2 * Real.pi : ℝ) : ℂ) * Complex.I)

theorem poleOK_pt₁ : PoleOK b hb (pt₁ b) := by simpa using poleOK_first b hb (u := 0) (by simp)
theorem poleOK_pt₂ : PoleOK b hb (pt₂ b) := by simpa using poleOK_second b hb (u := 0) (by simp)

def thirdDiff : Differential (extAtlas b hb) ℂ :=
  flatDifferential b hb (torusBase b hb).exterior_nonempty (normFun b hb (resid) (pt₁ b) (pt₂ b))
    (normFun_differentiableOn b hb (poleOK_pt₁ b hb) (poleOK_pt₂ b hb))
    (normFun_periodic b hb (poleOK_pt₁ b hb) (poleOK_pt₂ b hb))

def thirdKindRegular : Fin 2 → ℂ → ℂ :=
  ![fun z => eps b * resid * (ZE b hb (eps b * z) - Z b hb (pt₁ b + eps b * z - pt₂ b) -
      aConst b hb (pt₁ b) (pt₂ b)),
    fun z => eps b * resid * (Z b hb (pt₂ b + eps b * z - pt₁ b) - ZE b hb (eps b * z) -
      aConst b hb (pt₁ b) (pt₂ b))]

theorem thirdKindRegular_holo (i : Fin 2) :
    DifferentiableOn ℂ (thirdKindRegular b hb i) (Metric.closedBall 0 1) := by
  have hz : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖z‖ < 2 := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right] at hz; linarith
  have hZE : DifferentiableOn ℂ (fun z => ZE b hb (eps b * z)) (Metric.closedBall 0 1) :=
    (differentiableOn_zetaExcept _ 0).comp (by fun_prop) (fun z h =>
      notMem_diff_of_small b hb (small_z b hb (hz z h)))
  fin_cases i
  · simp only [thirdKindRegular, Fin.zero_eta, Matrix.cons_val_zero]
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.sub_const
    apply hZE.sub
    refine (differentiableOn_zeta _).comp (by fun_prop) (fun z h => ?_)
    have := cross_notMem b hb (i := 1) (j := 0) (by decide) (small_eps_z b hb (hz z h))
    simp only [kCenter_one, kCenter_zero] at this
    rw [Set.mem_compl_iff, show pt₁ b + eps b * z - pt₂ b = pt₁ b - pt₂ b + eps b * z by ring]
    exact this
  · simp only [thirdKindRegular, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.sub_const
    refine DifferentiableOn.sub ?_ hZE
    refine (differentiableOn_zeta _).comp (by fun_prop) (fun z h => ?_)
    have := cross_notMem b hb (i := 0) (j := 1) (by decide) (small_eps_z b hb (hz z h))
    simp only [kCenter_one, kCenter_zero] at this
    rw [Set.mem_compl_iff, show pt₂ b + eps b * z - pt₁ b = pt₂ b - pt₁ b + eps b * z by ring]
    exact this

theorem third_first_expand {z : ℂ} (hz : z ≠ 0) :
    eps b * (resid * (twoPole b hb (pt₁ b) (pt₂ b) (pt₁ b + eps b * z) -
      aConst b hb (pt₁ b) (pt₂ b))) = resid / z + thirdKindRegular b hb 0 z := by
  have he := eps_ne_zero b hb
  simp only [thirdKindRegular, Matrix.cons_val_zero, twoPole]
  rw [show pt₁ b + eps b * z - pt₁ b = eps b * z by ring, Z, zeta_eq_inv_add]
  field_simp
  ring

theorem third_second_expand {z : ℂ} (hz : z ≠ 0) :
    eps b * (resid * (twoPole b hb (pt₁ b) (pt₂ b) (pt₂ b + eps b * z) -
      aConst b hb (pt₁ b) (pt₂ b))) = -resid / z + thirdKindRegular b hb 1 z := by
  have he := eps_ne_zero b hb
  simp only [thirdKindRegular, Matrix.cons_val_one, Matrix.cons_val_zero, twoPole]
  rw [show pt₂ b + eps b * z - pt₂ b = eps b * z by ring, Z, zeta_eq_inv_add (lat b hb) (eps b * z)]
  field_simp
  ring

def thirdKindData : FixedScalarKernelData (torusBase b hb) (torusBaseAtlas b hb)
    markedFirst markedSecond :=
  scalarData b hb (thirdDiff b hb) resid (thirdKindRegular b hb) (thirdKindRegular_holo b hb)
    (fun x hx _ => by
      have h := (torusBase b hb).exterior_norm_first x hx
      have hz : (torusBase b hb).first x ≠ 0 := fun e => by rw [e, norm_zero] at h; linarith
      exact third_first_expand b hb hz)
    (fun x hx _ => by
      have h := (torusBase b hb).exterior_norm_second x hx
      have hz : (torusBase b hb).second x ≠ 0 := fun e => by rw [e, norm_zero] at h; linarith
      exact third_second_expand b hb hz)

/-! ### The normalized seed collection -/

def seedData : Unit ⊕ Unit → FixedScalarKernelData (torusBase b hb) (torusBaseAtlas b hb)
    markedFirst markedSecond :=
  Sum.elim (fun _ => firstKindData b hb) (fun _ => thirdKindData b hb)

theorem aChain_oneDiff : (aChain b hb).integral (oneDiff b hb) = 1 := by
  rw [oneDiff, aChain_integral]
  simp
  norm_num

theorem scalarKernelAt_eq (j : Unit ⊕ Unit) (k : Fin 2) (w : PoleCircle (seedData b hb j).radius) :
    (seedData b hb j).scalarKernelAt k w =
      kernelDiff b hb k (w := (w : ℂ)) (le_quarter_of_sphere
        (show (w : ℂ) ∈ Metric.sphere 0 rad by rcases j with _ | _ <;> exact w.2)) := by
  rcases j with _ | _ <;> rfl

/-- **The normalized fixed seeds of the marked flat torus.** -/
def torusSeeds : NormalizedSeedCollection (ι := Unit) (torusBase b hb) (torusBaseAtlas b hb)
    markedFirst markedSecond where
  data := seedData b hb
  oldSegments _ := 1
  oldA _ := aChain b hb
  oldA_closed _ := aChain_closed b hb
  seedAPeriods a j := by
    rcases j with _ | _
    · simp only [seedData, Sum.elim_inl, if_true]
      exact aChain_oneDiff b hb
    · simp only [seedData, Sum.elim_inr, reduceCtorEq, if_false]
      exact aChain_normFun b hb (poleOK_pt₁ b hb) (poleOK_pt₂ b hb)
  seedResidues j := by
    rcases j with _ | _
    · rfl
    · simp only [if_true]; rfl
  kernelAPeriods a j k w := by
    rw [scalarKernelAt_eq]
    exact aChain_normFun b hb (poleOK_kCenter₀ b hb k) (poleOK_kCenter b hb k
      (le_quarter_of_sphere (show (w : ℂ) ∈ Metric.sphere 0 rad by
        rcases j with _ | _ <;> exact w.2)))

/-! ### The Riemann bilinear identity on the rectangle -/

abbrev gT : ℂ → ℂ := twoPole b hb (pt₁ b) (pt₂ b)

def eB (x : ℝ) : ℂ := (x : ℂ) + ((b / 4 : ℝ) : ℂ) * I
def eT (x : ℝ) : ℂ := (x : ℂ) + ((5 * b / 4 : ℝ) : ℂ) * I
def eR (y : ℝ) : ℂ := ((5 / 4 : ℝ) : ℂ) + (y : ℂ) * I
def eL (y : ℝ) : ℂ := ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I

theorem eB_ext (x : ℝ) : proj b hb (eB b x) ∈ ext b hb := mem_ext_aLine b hb (by simp [eB])

theorem eT_ext (x : ℝ) : proj b hb (eT b x) ∈ ext b hb := by
  have he := eps_le_b b
  have hep := eps_pos b hb
  apply mem_ext_of_im b hb (δ := 1 / 4) (by nlinarith) 0 <;> simp [eT] <;> linarith

theorem eR_ext (y : ℝ) : proj b hb (eR y) ∈ ext b hb := by
  have he := eps_le_one b
  apply mem_ext_of_re b hb (δ₁ := 1 / 8) (δ₂ := 1 / 8) (by linarith) (by linarith) 0 0 <;>
    simp [eR] <;> norm_num

theorem eL_ext (y : ℝ) : proj b hb (eL y) ∈ ext b hb := mem_ext_bLine b hb (by simp [eL])

/-- The holomorphic part `F(W) = W (ζ₀(W-p₁) - ζ₀(W-p₂))`. -/
def Fr (W : ℂ) : ℂ := W * (ZE b hb (W - pt₁ b) - ZE b hb (W - pt₂ b))

abbrev Rect : Set ℂ := (uIcc (1 / 4 : ℝ) (5 / 4)) ×ℂ (uIcc (b / 4) (5 * b / 4))

theorem rect_notMem {W : ℂ} (hW : W ∈ Rect b) (k : Fin 2) :
    W - kCenter b k ∉ ((lat b hb).lattice \ {0} : Set ℂ) := by
  rintro ⟨hl, h0⟩
  apply h0
  obtain ⟨m, n, hm, hn⟩ := lat_re_im b hb hl
  rw [Complex.mem_reProdIm, uIcc_of_le (by norm_num), uIcc_of_le (by linarith)] at hW
  obtain ⟨⟨r1, r2⟩, i1, i2⟩ := hW
  have hn0 : n = 0 := by
    fin_cases k <;> simp [kCenter] at hn <;>
    · have a1 : (n : ℝ) * b < b := by linarith
      have a2 : -b < (n : ℝ) * b := by linarith
      have b1 : (n : ℝ) < 1 := by nlinarith
      have b2 : (-1 : ℝ) < n := by nlinarith
      have : n < 1 := by exact_mod_cast b1
      have : -1 < n := by exact_mod_cast b2
      omega
  have hm0 : m = 0 := by
    fin_cases k <;> simp [kCenter] at hm
    · have b1 : (m : ℝ) < 1 := by linarith
      have b2 : (-1 : ℝ) < m := by linarith
      have : m < 1 := by exact_mod_cast b1
      have : -1 < m := by exact_mod_cast b2
      omega
    · have b1 : (m : ℝ) < 1 := by linarith
      have b2 : (-1 : ℝ) < m := by linarith
      have : m < 1 := by exact_mod_cast b1
      have : -1 < m := by exact_mod_cast b2
      omega
  apply Complex.ext
  · simp [hm, hm0]
  · simp [hn, hn0]

theorem Fr_differentiableOn : DifferentiableOn ℂ (Fr b hb) (Rect b) := by
  unfold Fr
  apply DifferentiableOn.mul differentiableOn_id
  apply DifferentiableOn.sub
  · exact (differentiableOn_zetaExcept _ 0).comp (by fun_prop) (fun W hW =>
      rect_notMem b hb hW 1)
  · exact (differentiableOn_zetaExcept _ 0).comp (by fun_prop) (fun W hW =>
      rect_notMem b hb hW 0)

theorem mul_gT_eq {W : ℂ} (hW : proj b hb W ∈ ext b hb) :
    W * gT b hb W = Fr b hb W + pt₁ b * (1 / (W - pt₁ b)) - pt₂ b * (1 / (W - pt₂ b)) := by
  have h1 : W - pt₁ b ≠ 0 := fun h => poleOK_pt₁ b hb W hW (by rw [h]; exact zero_mem _)
  have h2 : W - pt₂ b ≠ 0 := fun h => poleOK_pt₂ b hb W hW (by rw [h]; exact zero_mem _)
  simp only [gT, twoPole, Fr, Z, ZE]
  rw [zeta_eq_inv_add, zeta_eq_inv_add]
  field_simp
  ring

theorem inv_sub_continuous {e : ℝ → ℂ} (he : Continuous e) (hext : ∀ t, proj b hb (e t) ∈ ext b hb)
    (p : ℂ) (hp : PoleOK b hb p) : Continuous (fun t => 1 / (e t - p)) :=
  continuous_const.div (he.sub continuous_const) (fun t h =>
    hp _ (hext t) (by rw [h]; exact zero_mem _))

theorem gT_continuous {e : ℝ → ℂ} (he : Continuous e) (hext : ∀ t, proj b hb (e t) ∈ ext b hb) :
    Continuous (fun t => gT b hb (e t)) := by
  rw [← continuousOn_univ]
  exact (twoPole_differentiableOn b hb (poleOK_pt₁ b hb) (poleOK_pt₂ b hb)).continuousOn.comp
    he.continuousOn (fun t _ => hext t)

/-- Splitting `∫ W g(W)` along one edge. -/
theorem edge_decomp {e : ℝ → ℂ} (he : Continuous e) (hext : ∀ t, proj b hb (e t) ∈ ext b hb)
    {α β : ℝ} (hrect : ∀ t ∈ uIcc α β, e t ∈ Rect b) :
    (∫ t in α..β, e t * gT b hb (e t)) =
      (∫ t in α..β, Fr b hb (e t)) + pt₁ b * (∫ t in α..β, 1 / (e t - pt₁ b)) -
        pt₂ b * (∫ t in α..β, 1 / (e t - pt₂ b)) := by
  have hF : IntervalIntegrable (fun t => Fr b hb (e t)) MeasureTheory.volume α β :=
    ((Fr_differentiableOn b hb).continuousOn.comp he.continuousOn hrect).intervalIntegrable
  have h1 := (inv_sub_continuous b hb he hext _ (poleOK_pt₁ b hb)).intervalIntegrable
    (μ := MeasureTheory.volume) α β
  have h2 := (inv_sub_continuous b hb he hext _ (poleOK_pt₂ b hb)).intervalIntegrable
    (μ := MeasureTheory.volume) α β
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hF (h1.const_mul _),
    ← intervalIntegral.integral_sub (hF.add (h1.const_mul _)) (h2.const_mul _)]
  apply integral_congr
  intro t _
  exact mul_gT_eq b hb (hext t)

include hb in
theorem eB_rect {x : ℝ} (hx : x ∈ uIcc (1 / 4 : ℝ) (5 / 4)) : eB b x ∈ Rect b := by
  rw [Complex.mem_reProdIm]
  refine ⟨by simpa [eB] using hx, ?_⟩
  simp only [eB, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add]
  rw [uIcc_of_le (by linarith)]
  exact ⟨le_rfl, by linarith⟩

include hb in
theorem eT_rect {x : ℝ} (hx : x ∈ uIcc (1 / 4 : ℝ) (5 / 4)) : eT b x ∈ Rect b := by
  rw [Complex.mem_reProdIm]
  refine ⟨by simpa [eT] using hx, ?_⟩
  simp only [eT, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add]
  rw [uIcc_of_le (by linarith)]
  exact ⟨by linarith, le_rfl⟩

include hb in
theorem eR_rect {y : ℝ} (hy : y ∈ uIcc (b / 4) (5 * b / 4)) : eR y ∈ Rect b := by
  rw [Complex.mem_reProdIm]
  refine ⟨?_, by simpa [eR] using hy⟩
  simp only [eR, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  rw [uIcc_of_le (by norm_num)]
  exact ⟨by norm_num, le_rfl⟩

include hb in
theorem eL_rect {y : ℝ} (hy : y ∈ uIcc (b / 4) (5 * b / 4)) : eL y ∈ Rect b := by
  rw [Complex.mem_reProdIm]
  refine ⟨?_, by simpa [eL] using hy⟩
  simp only [eL, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  rw [uIcc_of_le (by norm_num)]
  exact ⟨le_rfl, by norm_num⟩

theorem eB_cont : Continuous (eB b) := by unfold eB; fun_prop
theorem eT_cont : Continuous (eT b) := by unfold eT; fun_prop
theorem eR_cont : Continuous eR := by unfold eR; fun_prop
theorem eL_cont : Continuous eL := by unfold eL; fun_prop

/-- **Riemann's bilinear relation for `dW` and the third-kind differential `g dW`**:
`∫_B g - ib ∫_A g = 2πi (p₁ - p₂)`. -/
theorem bilinear_identity :
    I * (∫ y in (b / 4 : ℝ)..(5 * b / 4), gT b hb (eL y)) -
      (b : ℂ) * I * aConst b hb (pt₁ b) (pt₂ b) = 2 * Real.pi * I * (pt₁ b - pt₂ b) := by
  -- the holomorphic part integrates to zero
  have hF := integral_boundary_rect_eq_zero_of_differentiableOn (Fr b hb) (eB b (1 / 4))
    (eT b (5 / 4)) (by
      convert Fr_differentiableOn b hb using 2 <;> simp [eB, eT])
  have hzre : (eB b (1 / 4)).re = 1 / 4 := by simp [eB]
  have hzim : (eB b (1 / 4)).im = b / 4 := by simp [eB]
  have hwre : (eT b (5 / 4)).re = 5 / 4 := by simp [eT]
  have hwim : (eT b (5 / 4)).im = 5 * b / 4 := by simp [eT]
  simp only [hzre, hzim, hwre, hwim] at hF
  -- the principal parts integrate to `2πi`
  have hb4 : b / 4 < 3 * b / 4 := by linarith
  have hb5 : 3 * b / 4 < 5 * b / 4 := by linarith
  have h1 := rect_boundary_inv_sub (1 / 4) (5 / 4) (b / 4) (5 * b / 4) (pt₁ b)
    (by simp; norm_num) (by simp; norm_num) (by simpa using hb4) (by simpa using hb5)
  have h2 := rect_boundary_inv_sub (1 / 4) (5 / 4) (b / 4) (5 * b / 4) (pt₂ b)
    (by simp; norm_num) (by simp; norm_num) (by simpa using hb4) (by simpa using hb5)
  -- edge decompositions of `∫ W g(W)`
  have dB := edge_decomp b hb (eB_cont b) (eB_ext b hb) (fun x hx => eB_rect b hb hx)
  have dT := edge_decomp b hb (eT_cont b) (eT_ext b hb) (fun x hx => eT_rect b hb hx)
  have dR := edge_decomp b hb eR_cont (eR_ext b hb) (fun y hy => eR_rect b hb hy)
  have dL := edge_decomp b hb eL_cont (eL_ext b hb) (fun y hy => eL_rect b hb hy)
  simp only [eB, eT, eR, eL] at dB dT dR dL
  -- periodicity of `g` across opposite edges
  have gB := (gT_continuous b hb (eB_cont b) (eB_ext b hb)).intervalIntegrable
    (μ := MeasureTheory.volume) (1 / 4 : ℝ) (5 / 4)
  have gL := (gT_continuous b hb eL_cont (eL_ext b hb)).intervalIntegrable
    (μ := MeasureTheory.volume) (b / 4) (5 * b / 4)
  have wB : IntervalIntegrable (fun t => eB b t * gT b hb (eB b t)) MeasureTheory.volume
      (1 / 4 : ℝ) (5 / 4) :=
    ((eB_cont b).mul (gT_continuous b hb (eB_cont b) (eB_ext b hb))).intervalIntegrable _ _
  have wL : IntervalIntegrable (fun t => eL t * gT b hb (eL t)) MeasureTheory.volume
      (b / 4) (5 * b / 4) :=
    (eL_cont.mul (gT_continuous b hb eL_cont (eL_ext b hb))).intervalIntegrable _ _
  have pT : (∫ x in (1 / 4 : ℝ)..(5 / 4), eT b x * gT b hb (eT b x)) =
      (∫ x in (1 / 4 : ℝ)..(5 / 4), eB b x * gT b hb (eB b x)) +
        (b : ℂ) * I * ∫ x in (1 / 4 : ℝ)..(5 / 4), gT b hb (eB b x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add wB (gB.const_mul _)]
    apply integral_congr
    intro x _
    have hl : ((b : ℂ) * I) ∈ (lat b hb).lattice := mem_lat_of_re_im b hb 0 1 (by simp) (by simp)
    have hx : eT b x = eB b x + (b : ℂ) * I := by simp only [eT, eB]; push_cast; ring
    simp only
    rw [hx]
    simp only [gT]
    rw [twoPole_periodic b hb (poleOK_pt₁ b hb) (poleOK_pt₂ b hb) _ _ (eB_ext b hb x) hl]
    ring
  have pR : (∫ y in (b / 4 : ℝ)..(5 * b / 4), eR y * gT b hb (eR y)) =
      (∫ y in (b / 4 : ℝ)..(5 * b / 4), eL y * gT b hb (eL y)) +
        ∫ y in (b / 4 : ℝ)..(5 * b / 4), gT b hb (eL y) := by
    rw [← intervalIntegral.integral_add wL gL]
    apply integral_congr
    intro y _
    have hl : (1 : ℂ) ∈ (lat b hb).lattice := mem_lat_of_re_im b hb 1 0 (by simp) (by simp)
    have hy : eR y = eL y + 1 := by simp only [eR, eL]; push_cast; ring
    simp only
    rw [hy]
    simp only [gT]
    rw [twoPole_periodic b hb (poleOK_pt₁ b hb) (poleOK_pt₂ b hb) _ _ (eL_ext b hb y) hl]
    ring
  simp only [eB, eT, eR, eL] at pT pR
  have hA : aConst b hb (pt₁ b) (pt₂ b) =
      ∫ x in (1 / 4 : ℝ)..(5 / 4), gT b hb ((x : ℂ) + ((b / 4 : ℝ) : ℂ) * I) := rfl
  simp only [smul_eq_mul] at hF h1 h2
  simp only [eL]
  rw [hA]
  linear_combination hF + pt₁ b * h1 - pt₂ b * h2 + dB - dT + I * dR - I * dL + pT - I * pR

/-! ### The fixed B-period data -/

theorem bChain_thirdDiff : (bChain b hb).integral (thirdDiff b hb) = pt₁ b - pt₂ b := by
  rw [thirdDiff, bChain_integral]
  have gL := (gT_continuous b hb eL_cont (eL_ext b hb)).intervalIntegrable
    (μ := MeasureTheory.volume) (b / 4) (5 * b / 4)
  simp only [eL] at gL
  unfold normFun
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub gL
    intervalIntegrable_const, intervalIntegral.integral_const]
  have hB := bilinear_identity b hb
  simp only [eL] at hB
  have hres : resid * (2 * Real.pi * I) = 1 := by
    have hpi : (2 * Real.pi : ℂ) * I ≠ 0 := by
      apply mul_ne_zero _ I_ne_zero
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    simp only [resid]
    push_cast
    field_simp
  rw [real_smul, show ((5 * b / 4 - b / 4 : ℝ) : ℂ) = (b : ℂ) by push_cast; ring]
  linear_combination resid * hB + (pt₁ b - pt₂ b) * hres

theorem cChain_oneDiff (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    (cChain b hb r hr hr1).integral (oneDiff b hb) = pt₁ b - pt₂ b := by
  rw [cChain, oneDiff, segChain_integral, Fin.sum_univ_three]
  simp [cD, pt₁, pt₂]
  ring

theorem coefficientPrimitive_eq_of_eq {a : CoeffSpace} (h : ∀ n, a (0, n) = a (1, n)) :
    coefficientPrimitive a 0 = coefficientPrimitive a 1 := by
  have hf : coefficientFunction a 0 = coefficientFunction a 1 := by
    unfold coefficientFunction coefficientSeries
    congr 2
    funext n
    exact h n
  unfold coefficientPrimitive
  have key : ∀ (f g : ℂ → ℂ) (hf' : DifferentiableOn ℂ f (Metric.ball 0 1))
      (hg : DifferentiableOn ℂ g (Metric.ball 0 1)), f = g → diskPrimitive f hf' = diskPrimitive g hg := by
    rintro f g hf' hg rfl; rfl
  exact key _ _ _ _ hf

theorem regularCrossingLimit_first (r : ℝ) :
    regularCrossingLimit ((torusSeeds b hb).fixed (Sum.inl ())).seedCoefficients r = 0 := by
  unfold regularCrossingLimit
  rw [coefficientPrimitive_eq_of_eq (fun n => rfl)]
  ring

/-- **The fixed B-cycles, crossing arc and exact bilinear coupling of the marked flat torus.** -/
def torusBPeriods (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    FixedBPeriodData (torusSeeds b hb) r hr hr1 where
  oldSegments _ := 1
  oldB _ := bChain b hb
  oldB_closed _ := bChain_closed b hb
  crossing := crossingArc b hb r hr hr1
  bilinearCoupling i := by
    change (bChain b hb).integral (thirdDiff b hb) =
      (cChain b hb r hr hr1).integral (oneDiff b hb) +
        regularCrossingLimit ((torusSeeds b hb).fixed (Sum.inl i)).seedCoefficients r
    rw [bChain_thirdDiff, cChain_oneDiff, regularCrossingLimit_first, add_zero]

theorem bChain_oneDiff : (bChain b hb).integral (oneDiff b hb) = (b : ℂ) * I := by
  rw [oneDiff, bChain_integral]
  simp
  ring

/-- **The old period matrix is `(ib)`.** -/
theorem oldPeriodMatrix_eq (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    (torusBPeriods b hb r hr hr1).oldPeriodMatrix = fun _ _ => (b : ℂ) * I := by
  funext i j
  exact bChain_oneDiff b hb

end ArithCoh.Jorgenson.Degeneration.FayBaseTate
