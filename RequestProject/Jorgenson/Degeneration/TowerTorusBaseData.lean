module

public import RequestProject.Jorgenson.Degeneration.TowerTorusBaseKernels
public import RequestProject.Jorgenson.Degeneration.FayBaseTateData

/-!
# Fixed-base Fay data for a marked pair of the extended torus atlas

The analogue of `FayBaseTateData` for a marked pair `M : PairSpec b hb d` of `torusAtlasR b hb d`:

* `firstKindDataQ M`: seed `dW` (A-period 1, residue 0);
* `thirdKindDataQ M`: seed `(2πi)⁻¹ (ζ(W-p₁) - ζ(W-p₂) - A) dW`;
* `torusSeedsQ M : NormalizedSeedCollection (ι := Unit) M.B (torusAtlasR b hb d) M.e₁ M.e₂`;
* `bilinear_identityQ`: `∫_B g - ib ∫_A g = 2πi (p₁ - p₂)` on the rectangle
  `[1/4, 5/4] × [b/8, 9b/8]`;
* `torusBPeriodsQ M r hr hr1 : FixedBPeriodData (torusSeedsQ M) r hr hr1`;
* `oldPeriodMatrixQ_eq`: the old period matrix is `(ib)`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex intervalIntegral
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FayBaseTate
open ArithCoh.Jorgenson.Degeneration.PairTower

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerTorusBase

variable {b : ℝ} {hb : 0 < b} {d : ℕ}
variable (M : PairSpec b hb d)

/-! ### The first-kind seed `dW` -/

def oneDiffQ : Differential (extAtlasQ M) ℂ :=
  flatDifferentialR b hb d M.B.exterior_nonempty (fun _ => 1)
    (differentiableOn_const 1) (fun _ _ _ _ => rfl)

theorem coefficient_oneDiffQ (i : IdxR d) (z : ℂ) :
    coefficient (oneDiffQ M) i z = scaleR b d i := by
  simp [oneDiffQ]

def firstKindDataQ : FixedScalarKernelData M.B (torusAtlasR b hb d) M.e₁ M.e₂ :=
  scalarDataQ M (oneDiffQ M) 0 (firstKindRegular b) (fun _ => differentiableOn_const _)
    (fun x _ _ => by simp [coefficient_oneDiffQ, firstKindRegular, M.scale₁])
    (fun x _ _ => by simp [coefficient_oneDiffQ, firstKindRegular, M.scale₂])

/-! ### The third-kind seed -/

def thirdDiffQ : Differential (extAtlasQ M) ℂ :=
  flatDifferentialR b hb d M.B.exterior_nonempty (normFunQ b hb resid M.p₁ M.p₂)
    (normFunQ_differentiableOn M (poleOK_p₁ M) (poleOK_p₂ M))
    (normFunQ_periodic M (poleOK_p₁ M) (poleOK_p₂ M))

def thirdKindRegularQ : Fin 2 → ℂ → ℂ :=
  ![fun z => eps b * resid * (ZE b hb (eps b * z) - Z b hb (M.p₁ + eps b * z - M.p₂) -
      aConstQ b hb M.p₁ M.p₂),
    fun z => eps b * resid * (Z b hb (M.p₂ + eps b * z - M.p₁) - ZE b hb (eps b * z) -
      aConstQ b hb M.p₁ M.p₂)]

theorem thirdKindRegularQ_holo (i : Fin 2) :
    DifferentiableOn ℂ (thirdKindRegularQ M i) (Metric.closedBall 0 1) := by
  have hz : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖z‖ < 2 := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right] at hz; linarith
  have hZE : DifferentiableOn ℂ (fun z => ZE b hb (eps b * z)) (Metric.closedBall 0 1) :=
    (differentiableOn_zetaExcept _ 0).comp (by fun_prop) (fun z h =>
      notMem_diff_of_small b hb (small_z b hb (hz z h)))
  fin_cases i
  · simp only [thirdKindRegularQ, Fin.zero_eta, Matrix.cons_val_zero]
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.sub_const
    apply hZE.sub
    refine (differentiableOn_zeta _).comp (by fun_prop) (fun z h => ?_)
    have := cross_notMemQ M (i := 1) (j := 0) (by decide) (small_eps_z b hb (hz z h))
    simp only [kCenterQ, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    rw [Set.mem_compl_iff, show M.p₁ + eps b * z - M.p₂ = M.p₁ - M.p₂ + eps b * z by ring]
    exact this
  · simp only [thirdKindRegularQ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.sub_const
    refine DifferentiableOn.sub ?_ hZE
    refine (differentiableOn_zeta _).comp (by fun_prop) (fun z h => ?_)
    have := cross_notMemQ M (i := 0) (j := 1) (by decide) (small_eps_z b hb (hz z h))
    simp only [kCenterQ, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    rw [Set.mem_compl_iff, show M.p₂ + eps b * z - M.p₁ = M.p₂ - M.p₁ + eps b * z by ring]
    exact this

theorem third_first_expandQ {z : ℂ} (hz : z ≠ 0) :
    eps b * (resid * (twoPole b hb M.p₁ M.p₂ (M.p₁ + eps b * z) -
      aConstQ b hb M.p₁ M.p₂)) = resid / z + thirdKindRegularQ M 0 z := by
  have he := eps_ne_zero b hb
  simp only [thirdKindRegularQ, Matrix.cons_val_zero, twoPole]
  rw [show M.p₁ + eps b * z - M.p₁ = eps b * z by ring, Z, zeta_eq_inv_add]
  field_simp
  ring

theorem third_second_expandQ {z : ℂ} (hz : z ≠ 0) :
    eps b * (resid * (twoPole b hb M.p₁ M.p₂ (M.p₂ + eps b * z) -
      aConstQ b hb M.p₁ M.p₂)) = -resid / z + thirdKindRegularQ M 1 z := by
  have he := eps_ne_zero b hb
  simp only [thirdKindRegularQ, Matrix.cons_val_one, Matrix.cons_val_zero, twoPole]
  rw [show M.p₂ + eps b * z - M.p₂ = eps b * z by ring, Z,
    zeta_eq_inv_add (lat b hb) (eps b * z)]
  field_simp
  ring

def thirdKindDataQ : FixedScalarKernelData M.B (torusAtlasR b hb d) M.e₁ M.e₂ :=
  scalarDataQ M (thirdDiffQ M) resid (thirdKindRegularQ M) (thirdKindRegularQ_holo M)
    (fun x hx _ => by
      have h := M.B.exterior_norm_first x hx
      have hz : M.B.first x ≠ 0 := fun e => by rw [e, norm_zero] at h; linarith
      change scaleR b d M.e₁ * normFunQ b hb resid M.p₁ M.p₂ (flatR b d M.e₁ (M.B.first x)) = _
      rw [coeff_first_flat]
      exact third_first_expandQ M hz)
    (fun x hx _ => by
      have h := M.B.exterior_norm_second x hx
      have hz : M.B.second x ≠ 0 := fun e => by rw [e, norm_zero] at h; linarith
      change scaleR b d M.e₂ * normFunQ b hb resid M.p₁ M.p₂ (flatR b d M.e₂ (M.B.second x)) = _
      rw [coeff_second_flat]
      exact third_second_expandQ M hz)

/-! ### The normalized seed collection -/

def seedDataQ : Unit ⊕ Unit → FixedScalarKernelData M.B (torusAtlasR b hb d) M.e₁ M.e₂ :=
  Sum.elim (fun _ => firstKindDataQ M) (fun _ => thirdKindDataQ M)

theorem aChainQ_oneDiff : (aChainQ M).integral (oneDiffQ M) = 1 := by
  rw [oneDiffQ, aChainQ_integral]
  simp
  norm_num

theorem scalarKernelAtQ_eq (j : Unit ⊕ Unit) (k : Fin 2)
    (w : PoleCircle (seedDataQ M j).radius) :
    (seedDataQ M j).scalarKernelAt k w =
      kernelDiffQ M k (w := (w : ℂ)) (le_quarter_of_sphere
        (show (w : ℂ) ∈ Metric.sphere 0 rad by rcases j with _ | _ <;> exact w.2)) := by
  rcases j with _ | _ <;> rfl

/-- **The normalized fixed seeds of a marked pair.** -/
def torusSeedsQ : NormalizedSeedCollection (ι := Unit) M.B (torusAtlasR b hb d) M.e₁ M.e₂ where
  data := seedDataQ M
  oldSegments _ := 1
  oldA _ := aChainQ M
  oldA_closed _ := aChainQ_closed M
  seedAPeriods a j := by
    rcases j with _ | _
    · simp only [seedDataQ, Sum.elim_inl, if_true]
      exact aChainQ_oneDiff M
    · simp only [seedDataQ, Sum.elim_inr, reduceCtorEq, if_false]
      exact aChainQ_normFun M (poleOK_p₁ M) (poleOK_p₂ M)
  seedResidues j := by
    rcases j with _ | _
    · rfl
    · simp only [if_true]; rfl
  kernelAPeriods a j k w := by
    rw [scalarKernelAtQ_eq]
    exact aChainQ_normFun M (poleOK_kCenterQ₀ M k) (poleOK_kCenterQ M k
      (le_quarter_of_sphere (show (w : ℂ) ∈ Metric.sphere 0 rad by
        rcases j with _ | _ <;> exact w.2)))

/-! ### The Riemann bilinear identity on the rectangle -/

abbrev gQ : ℂ → ℂ := twoPole b hb M.p₁ M.p₂

def eBQ (b : ℝ) (x : ℝ) : ℂ := (x : ℂ) + ((b / 8 : ℝ) : ℂ) * I
def eTQ (b : ℝ) (x : ℝ) : ℂ := (x : ℂ) + ((9 * b / 8 : ℝ) : ℂ) * I

theorem eBQ_ext (x : ℝ) : proj b hb (eBQ b x) ∈ extQ M := mem_extQ_aLine M (by simp [eBQ])

theorem eTQ_ext (x : ℝ) : proj b hb (eTQ b x) ∈ extQ M := by
  have hep := eps_pos b hb
  have hlo := M.lo
  have hhi := M.hi
  apply mem_extQ_of_im M (δ := eps b / b) (by rw [div_mul_cancel₀ _ hb.ne']; linarith) 0 <;>
    rw [div_mul_cancel₀ _ hb.ne'] <;> simp [eTQ] <;> linarith

theorem eRQ_ext (y : ℝ) : proj b hb (eR y) ∈ extQ M := by
  have he := eps_le_one b
  apply mem_extQ_of_re M (δ₁ := 1 / 8) (δ₂ := 1 / 8) (by linarith) (by linarith) 0 0 <;>
    simp [eR] <;> norm_num

theorem eLQ_ext (y : ℝ) : proj b hb (eL y) ∈ extQ M := mem_extQ_bLine M (by simp [eL])

/-- The holomorphic part `F(W) = W (ζ₀(W-p₁) - ζ₀(W-p₂))`. -/
def FrQ (W : ℂ) : ℂ := W * (ZE b hb (W - M.p₁) - ZE b hb (W - M.p₂))

abbrev RectQ (b : ℝ) : Set ℂ := (uIcc (1 / 4 : ℝ) (5 / 4)) ×ℂ (uIcc (b / 8) (9 * b / 8))

theorem h_lt : b / 8 < M.h ∧ M.h < 9 * b / 8 := by
  have hep := eps_pos b hb
  have hlo := M.lo
  have hhi := M.hi
  constructor <;> linarith

theorem rectQ_notMem {W : ℂ} (hW : W ∈ RectQ b) (k : Fin 2) :
    W - kCenterQ M k ∉ ((lat b hb).lattice \ {0} : Set ℂ) := by
  rintro ⟨hl, h0⟩
  apply h0
  obtain ⟨m, n, hm, hn⟩ := lat_re_im b hb hl
  rw [Complex.mem_reProdIm, uIcc_of_le (by norm_num), uIcc_of_le (by linarith)] at hW
  obtain ⟨⟨r1, r2⟩, i1, i2⟩ := hW
  obtain ⟨hh1, hh2⟩ := h_lt M
  have hn0 : n = 0 := by
    fin_cases k <;> simp [kCenterQ] at hn <;>
    · have a1 : (n : ℝ) * b < b := by linarith
      have a2 : -b < (n : ℝ) * b := by linarith
      have b1 : (n : ℝ) < 1 := by nlinarith
      have b2 : (-1 : ℝ) < n := by nlinarith
      have : n < 1 := by exact_mod_cast b1
      have : -1 < n := by exact_mod_cast b2
      omega
  have hm0 : m = 0 := by
    fin_cases k <;> simp [kCenterQ] at hm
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

theorem FrQ_differentiableOn : DifferentiableOn ℂ (FrQ M) (RectQ b) := by
  unfold FrQ
  apply DifferentiableOn.mul differentiableOn_id
  apply DifferentiableOn.sub
  · exact (differentiableOn_zetaExcept _ 0).comp (by fun_prop) (fun W hW =>
      rectQ_notMem M hW 1)
  · exact (differentiableOn_zetaExcept _ 0).comp (by fun_prop) (fun W hW =>
      rectQ_notMem M hW 0)

theorem mul_gQ_eq {W : ℂ} (hW : proj b hb W ∈ extQ M) :
    W * gQ M W = FrQ M W + M.p₁ * (1 / (W - M.p₁)) - M.p₂ * (1 / (W - M.p₂)) := by
  have h1 : W - M.p₁ ≠ 0 := fun h => poleOK_p₁ M W hW (by rw [h]; exact zero_mem _)
  have h2 : W - M.p₂ ≠ 0 := fun h => poleOK_p₂ M W hW (by rw [h]; exact zero_mem _)
  simp only [gQ, twoPole, FrQ, Z, ZE]
  rw [zeta_eq_inv_add, zeta_eq_inv_add]
  field_simp
  ring

theorem inv_sub_continuousQ {e : ℝ → ℂ} (he : Continuous e)
    (hext : ∀ t, proj b hb (e t) ∈ extQ M) (p : ℂ) (hp : PoleOKQ M p) :
    Continuous (fun t => 1 / (e t - p)) :=
  continuous_const.div (he.sub continuous_const) (fun t h =>
    hp _ (hext t) (by rw [h]; exact zero_mem _))

theorem gQ_continuous {e : ℝ → ℂ} (he : Continuous e) (hext : ∀ t, proj b hb (e t) ∈ extQ M) :
    Continuous (fun t => gQ M (e t)) := by
  rw [← continuousOn_univ]
  exact (twoPole_differentiableOnQ M (poleOK_p₁ M) (poleOK_p₂ M)).continuousOn.comp
    he.continuousOn (fun t _ => hext t)

/-- Splitting `∫ W g(W)` along one edge. -/
theorem edge_decompQ {e : ℝ → ℂ} (he : Continuous e) (hext : ∀ t, proj b hb (e t) ∈ extQ M)
    {α β : ℝ} (hrect : ∀ t ∈ uIcc α β, e t ∈ RectQ b) :
    (∫ t in α..β, e t * gQ M (e t)) =
      (∫ t in α..β, FrQ M (e t)) + M.p₁ * (∫ t in α..β, 1 / (e t - M.p₁)) -
        M.p₂ * (∫ t in α..β, 1 / (e t - M.p₂)) := by
  have hF : IntervalIntegrable (fun t => FrQ M (e t)) MeasureTheory.volume α β :=
    ((FrQ_differentiableOn M).continuousOn.comp he.continuousOn hrect).intervalIntegrable
  have h1 := (inv_sub_continuousQ M he hext _ (poleOK_p₁ M)).intervalIntegrable
    (μ := MeasureTheory.volume) α β
  have h2 := (inv_sub_continuousQ M he hext _ (poleOK_p₂ M)).intervalIntegrable
    (μ := MeasureTheory.volume) α β
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hF (h1.const_mul _),
    ← intervalIntegral.integral_sub (hF.add (h1.const_mul _)) (h2.const_mul _)]
  apply integral_congr
  intro t _
  exact mul_gQ_eq M (hext t)

include hb in
theorem eBQ_rect {x : ℝ} (hx : x ∈ uIcc (1 / 4 : ℝ) (5 / 4)) : eBQ b x ∈ RectQ b := by
  rw [Complex.mem_reProdIm]
  refine ⟨by simpa [eBQ] using hx, ?_⟩
  simp only [eBQ, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add]
  rw [uIcc_of_le (by linarith)]
  exact ⟨le_rfl, by linarith⟩

include hb in
theorem eTQ_rect {x : ℝ} (hx : x ∈ uIcc (1 / 4 : ℝ) (5 / 4)) : eTQ b x ∈ RectQ b := by
  rw [Complex.mem_reProdIm]
  refine ⟨by simpa [eTQ] using hx, ?_⟩
  simp only [eTQ, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add]
  rw [uIcc_of_le (by linarith)]
  exact ⟨by linarith, le_rfl⟩

include hb in
theorem eRQ_rect {y : ℝ} (hy : y ∈ uIcc (b / 8) (9 * b / 8)) : eR y ∈ RectQ b := by
  rw [Complex.mem_reProdIm]
  refine ⟨?_, by simpa [eR] using hy⟩
  simp only [eR, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  rw [uIcc_of_le (by norm_num)]
  exact ⟨by norm_num, le_rfl⟩

include hb in
theorem eLQ_rect {y : ℝ} (hy : y ∈ uIcc (b / 8) (9 * b / 8)) : eL y ∈ RectQ b := by
  rw [Complex.mem_reProdIm]
  refine ⟨?_, by simpa [eL] using hy⟩
  simp only [eL, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  rw [uIcc_of_le (by norm_num)]
  exact ⟨le_rfl, by norm_num⟩

theorem eBQ_cont : Continuous (eBQ b) := by unfold eBQ; fun_prop
theorem eTQ_cont : Continuous (eTQ b) := by unfold eTQ; fun_prop

/-- **Riemann's bilinear relation for `dW` and the third-kind differential `g dW`**:
`∫_B g - ib ∫_A g = 2πi (p₁ - p₂)`. -/
theorem bilinear_identityQ :
    I * (∫ y in (b / 8 : ℝ)..(9 * b / 8), gQ M (eL y)) -
      (b : ℂ) * I * aConstQ b hb M.p₁ M.p₂ = 2 * Real.pi * I * (M.p₁ - M.p₂) := by
  have hF := integral_boundary_rect_eq_zero_of_differentiableOn (FrQ M) (eBQ b (1 / 4))
    (eTQ b (5 / 4)) (by
      convert FrQ_differentiableOn M using 2 <;> simp [eBQ, eTQ])
  have hzre : (eBQ b (1 / 4)).re = 1 / 4 := by simp [eBQ]
  have hzim : (eBQ b (1 / 4)).im = b / 8 := by simp [eBQ]
  have hwre : (eTQ b (5 / 4)).re = 5 / 4 := by simp [eTQ]
  have hwim : (eTQ b (5 / 4)).im = 9 * b / 8 := by simp [eTQ]
  simp only [hzre, hzim, hwre, hwim] at hF
  obtain ⟨hh1, hh2⟩ := h_lt M
  have h1 := rect_boundary_inv_sub (1 / 4) (5 / 4) (b / 8) (9 * b / 8) M.p₁
    (by simp; norm_num) (by simp; norm_num) (by simpa using hh1) (by simpa using hh2)
  have h2 := rect_boundary_inv_sub (1 / 4) (5 / 4) (b / 8) (9 * b / 8) M.p₂
    (by simp; norm_num) (by simp; norm_num) (by simpa using hh1) (by simpa using hh2)
  have dB := edge_decompQ M (eBQ_cont) (eBQ_ext M) (fun x hx => eBQ_rect (hb := hb) hx)
  have dT := edge_decompQ M (eTQ_cont) (eTQ_ext M) (fun x hx => eTQ_rect (hb := hb) hx)
  have dR := edge_decompQ M eR_cont (eRQ_ext M) (fun y hy => eRQ_rect (hb := hb) hy)
  have dL := edge_decompQ M eL_cont (eLQ_ext M) (fun y hy => eLQ_rect (hb := hb) hy)
  simp only [eBQ, eTQ, eR, eL] at dB dT dR dL
  have gB := (gQ_continuous M (eBQ_cont) (eBQ_ext M)).intervalIntegrable
    (μ := MeasureTheory.volume) (1 / 4 : ℝ) (5 / 4)
  have gL := (gQ_continuous M eL_cont (eLQ_ext M)).intervalIntegrable
    (μ := MeasureTheory.volume) (b / 8) (9 * b / 8)
  have wB : IntervalIntegrable (fun t => eBQ b t * gQ M (eBQ b t)) MeasureTheory.volume
      (1 / 4 : ℝ) (5 / 4) :=
    ((eBQ_cont).mul (gQ_continuous M (eBQ_cont) (eBQ_ext M))).intervalIntegrable _ _
  have wL : IntervalIntegrable (fun t => eL t * gQ M (eL t)) MeasureTheory.volume
      (b / 8) (9 * b / 8) :=
    (eL_cont.mul (gQ_continuous M eL_cont (eLQ_ext M))).intervalIntegrable _ _
  have pT : (∫ x in (1 / 4 : ℝ)..(5 / 4), eTQ b x * gQ M (eTQ b x)) =
      (∫ x in (1 / 4 : ℝ)..(5 / 4), eBQ b x * gQ M (eBQ b x)) +
        (b : ℂ) * I * ∫ x in (1 / 4 : ℝ)..(5 / 4), gQ M (eBQ b x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add wB (gB.const_mul _)]
    apply integral_congr
    intro x _
    have hl : ((b : ℂ) * I) ∈ (lat b hb).lattice := mem_lat_of_re_im b hb 0 1 (by simp) (by simp)
    have hx : eTQ b x = eBQ b x + (b : ℂ) * I := by simp only [eTQ, eBQ]; push_cast; ring
    simp only
    rw [hx]
    simp only [gQ]
    rw [twoPole_periodicQ M (poleOK_p₁ M) (poleOK_p₂ M) _ _ (eBQ_ext M x) hl]
    ring
  have pR : (∫ y in (b / 8 : ℝ)..(9 * b / 8), eR y * gQ M (eR y)) =
      (∫ y in (b / 8 : ℝ)..(9 * b / 8), eL y * gQ M (eL y)) +
        ∫ y in (b / 8 : ℝ)..(9 * b / 8), gQ M (eL y) := by
    rw [← intervalIntegral.integral_add wL gL]
    apply integral_congr
    intro y _
    have hl : (1 : ℂ) ∈ (lat b hb).lattice := mem_lat_of_re_im b hb 1 0 (by simp) (by simp)
    have hy : eR y = eL y + 1 := by simp only [eR, eL]; push_cast; ring
    simp only
    rw [hy]
    simp only [gQ]
    rw [twoPole_periodicQ M (poleOK_p₁ M) (poleOK_p₂ M) _ _ (eLQ_ext M y) hl]
    ring
  simp only [eBQ, eTQ, eR, eL] at pT pR
  have hA : aConstQ b hb M.p₁ M.p₂ =
      ∫ x in (1 / 4 : ℝ)..(5 / 4), gQ M ((x : ℂ) + ((b / 8 : ℝ) : ℂ) * I) := rfl
  simp only [smul_eq_mul] at hF h1 h2
  simp only [eL]
  rw [hA]
  linear_combination hF + M.p₁ * h1 - M.p₂ * h2 + dB - dT + I * dR - I * dL + pT - I * pR

/-! ### The fixed B-period data -/

theorem bChainQ_thirdDiff : (bChainQ M).integral (thirdDiffQ M) = M.p₁ - M.p₂ := by
  rw [thirdDiffQ, bChainQ_integral]
  have gL := (gQ_continuous M eL_cont (eLQ_ext M)).intervalIntegrable
    (μ := MeasureTheory.volume) (b / 8) (9 * b / 8)
  simp only [eL] at gL
  unfold normFunQ
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub gL
    intervalIntegrable_const, intervalIntegral.integral_const]
  have hB := bilinear_identityQ M
  simp only [eL] at hB
  have hres : resid * (2 * Real.pi * I) = 1 := by
    have hpi : (2 * Real.pi : ℂ) * I ≠ 0 := by
      apply mul_ne_zero _ I_ne_zero
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    simp only [resid]
    push_cast
    field_simp
  rw [real_smul, show ((9 * b / 8 - b / 8 : ℝ) : ℂ) = (b : ℂ) by push_cast; ring]
  linear_combination resid * hB + (M.p₁ - M.p₂) * hres

theorem cChainQ_oneDiff (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    (cChainQ M r hr hr1).integral (oneDiffQ M) = M.p₁ - M.p₂ := by
  rw [cChainQ, oneDiffQ, segChainQ_integral, Fin.sum_univ_three, M.p₁_sub_p₂]
  simp [cDQ]

theorem regularCrossingLimitQ_first (r : ℝ) :
    regularCrossingLimit ((torusSeedsQ M).fixed (Sum.inl ())).seedCoefficients r = 0 := by
  unfold regularCrossingLimit
  rw [coefficientPrimitive_eq_of_eq (fun n => rfl)]
  ring

/-- **The fixed B-cycles, crossing arc and exact bilinear coupling of a marked pair.** -/
def torusBPeriodsQ (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    FixedBPeriodData (torusSeedsQ M) r hr hr1 where
  oldSegments _ := 1
  oldB _ := bChainQ M
  oldB_closed _ := bChainQ_closed M
  crossing := crossingArcQ M r hr hr1
  bilinearCoupling i := by
    change (bChainQ M).integral (thirdDiffQ M) =
      (cChainQ M r hr hr1).integral (oneDiffQ M) +
        regularCrossingLimit ((torusSeedsQ M).fixed (Sum.inl i)).seedCoefficients r
    rw [bChainQ_thirdDiff, cChainQ_oneDiff, regularCrossingLimitQ_first, add_zero]

theorem bChainQ_oneDiff : (bChainQ M).integral (oneDiffQ M) = (b : ℂ) * I := by
  rw [oneDiffQ, bChainQ_integral]
  simp
  ring

/-- **The old period matrix is `(ib)`.** -/
theorem oldPeriodMatrixQ_eq (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    (torusBPeriodsQ M r hr hr1).oldPeriodMatrix = fun _ _ => (b : ℂ) * I := by
  funext i j
  exact bChainQ_oneDiff M

end ArithCoh.Jorgenson.Degeneration.TowerTorusBase
