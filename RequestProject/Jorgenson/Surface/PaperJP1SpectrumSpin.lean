module

public import RequestProject.Jorgenson.Surface.PaperJP1SpectrumSections
public import RequestProject.Jorgenson.Surface.PaperJP1SpectrumCalculus

/-!
# The spin spectrum of `P¹`: `P1SpinSpectrumIdentification`

`S = O(−1)` on `P¹` with the round metric (`p1Spin`, `p1RoundMetric`): north cocycle
`g_NS(z) = −I/z`, area density `4/w²`, spin metric `w/2`, `w = 1 + |z|²`, so the AtlasPort `L²`
density in the north chart is `2/w` (half of `muS`'s `4/w`).

* `secN k P = P(z,z̄) w^{-(k+1)}`, `secS k P` (the reversed polynomial `w^k w̄^{k+1} P(1/w)`
  over `(1+|w|²)^{k+1}`): for `P ∈ V_k`, `secN k P z = (−I/z) · I secS k P (1/z)`
  (`secN_rel`), so `√2 secN`, `√2 I secS` is a smooth section `spinSec k P`.
* `spinSec_eigen`: for `P ∈ E_k` (`Lop (k+1) P = (k+1)² P`), `⟪∂̄s, ∂̄v⟫ = ((k+1)²/4) ⟪s, v⟫`
  for every smooth `v` (`eigen_pairing` + `lop_identity`); hence `(1 + ∂̄*∂̄)⁻¹ s =
  (1 + (k+1)²/4)⁻¹ s`.
* `Φ s = toLp (coef s / √2) ∈ L2S` preserves inner products, and sends the sections of the
  `spinBasis` eigen-polynomials to `spinBasis`; `closure_span_transfer` makes them a Hilbert
  basis `p1SpinBasis` of AtlasPort's `L²(S)`.
* `p1SpinSpectrumIdentification : P1SpinSpectrumIdentification` (`c = 4`, eigenvalues
  `(k+1)²`, multiplicity `2(k+1)`).
-/

@[expose] public noncomputable section

open Set Topology Filter MeasureTheory MvPolynomial
open scoped ContDiff InnerProductSpace ComplexConjugate
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.ForwardSphere.SpinGeometric ArithCoh.Jorgenson.ForwardSphere.SpinL2
open ArithCoh.Jorgenson.ForwardSphere.SpinMult ArithCoh.Jorgenson.ForwardSphere.SpinComplete

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum

/-! ### Polynomial sections in the two charts -/

theorem ev2_eq_sum (P : R2) (z : ℂ) :
    ev2 P z = ∑ d ∈ P.support, coeff d P * (z ^ d 0 * conj z ^ d 1) := by
  rw [ev2, eval_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_two]
  simp

/-- The north chart function `P w^{-(k+1)}`. -/
def secN (k : ℕ) (P : R2) (z : ℂ) : ℂ := ev2 P z / wc z ^ (k + 1)

/-- The south chart function: the reversed polynomial `∑ c_d w^{k-a} w̄^{k+1-b}` over
`(1+|w|²)^{k+1}`. -/
def secS (k : ℕ) (P : R2) (w : ℂ) : ℂ :=
  (∑ d ∈ P.support, coeff d P * (w ^ (k - d 0) * conj w ^ (k + 1 - d 1))) / wc w ^ (k + 1)

theorem secN_eq_sec (k : ℕ) (P : R2) : secN k P = sec (k + 1) P := by
  funext z; rfl

theorem contDiff_ev2 (P : R2) : ContDiff ℝ ∞ (ev2 P) := by
  rw [← coe_ev P]; exact smoothFn_smooth _

theorem contDiff_secN (k : ℕ) (P : R2) : ContDiff ℝ ∞ (secN k P) := by
  have e : secN k P = fun z => ev2 P z * (wc z ^ (k + 1))⁻¹ := by
    funext z; rw [secN, div_eq_mul_inv]
  rw [e]
  exact (contDiff_ev2 P).mul ((contDiff_wc.pow _).inv fun z => pow_ne_zero _ (wc_ne_zero z))

theorem contDiff_conj : ContDiff ℝ ∞ fun z : ℂ => conj z := Complex.conjCLE.contDiff

theorem contDiff_secS (k : ℕ) (P : R2) : ContDiff ℝ ∞ (secS k P) := by
  have e : secS k P = fun w => (∑ d ∈ P.support, coeff d P * (w ^ (k - d 0) *
      conj w ^ (k + 1 - d 1))) * (wc w ^ (k + 1))⁻¹ := by
    funext z; rw [secS, div_eq_mul_inv]
  rw [e]
  refine ContDiff.mul ?_ ((contDiff_wc.pow _).inv fun z => pow_ne_zero _ (wc_ne_zero z))
  refine ContDiff.sum fun d _ => contDiff_const.mul ((contDiff_id.pow _).mul (contDiff_conj.pow _))

theorem wc_inv {z : ℂ} (hz : z ≠ 0) : wc z⁻¹ = wc z / (z * conj z) := by
  have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hr : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hz).ne'
  rw [hzz, wc, wc, norm_inv]
  push_cast
  field_simp
  ring

/-- The reversal relation: `secN k P z = z⁻¹ · secS k P (1/z)` for `P ∈ V_k`, `z ≠ 0`. -/
theorem secN_rel {k : ℕ} {P : R2} (hP : P ∈ Vk k) {z : ℂ} (hz : z ≠ 0) :
    secN k P z = z⁻¹ * secS k P z⁻¹ := by
  rw [mem_Vk] at hP
  have hcz : conj z ≠ 0 := (map_ne_zero _).mpr hz
  have hw := wc_ne_zero z
  rw [secN, secS, ev2_eq_sum, wc_inv hz, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have ha : d 0 ≤ k := (monomial_le_degreeOf 0 hd).trans hP.1
  have hb : d 1 ≤ k + 1 := (monomial_le_degreeOf 1 hd).trans hP.2
  have e1 : z ^ (k + 1) = z ^ d 0 * z ^ (k - d 0) * z := by
    rw [← pow_add, ← pow_succ, Nat.add_sub_cancel' ha]
  have e2 : conj z ^ (k + 1) = conj z ^ d 1 * conj z ^ (k + 1 - d 1) := by
    rw [← pow_add, Nat.add_sub_cancel' hb]
  rw [map_inv₀, div_pow, mul_pow, e1, e2]
  simp only [inv_pow]
  have h1 : z ^ (k - d 0) ≠ 0 := pow_ne_zero _ hz
  have h2 : conj z ^ (k + 1 - d 1) ≠ 0 := pow_ne_zero _ hcz
  field_simp

/-! ### The differential identity on `E_k` -/

theorem localDbar_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    localDbar (fun z => c * f z) z = c * localDbar f z := by
  simp only [localDbar]
  rw [show (fun z => c * f z) = fun z => c • f z from rfl, fderiv_fun_const_smul hf, map_smul,
    smul_eq_mul]

theorem localDz_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    localDz (fun z => c * f z) z = c * localDz f z := by
  simp only [localDz]
  rw [show (fun z => c * f z) = fun z => c • f z from rfl, fderiv_fun_const_smul hf, map_smul,
    smul_eq_mul]

theorem coe_secA (k : ℕ) (P : R2) :
    ((ev zA zbA P * vA ^ (k + 1) : SmoothFn) : ℂ → ℂ) = secN k P := by
  rw [coe_ev_mul_vA_pow]; rfl

/-- In `SmoothFn`: `∂_z (w ∂_{z̄} X) = −(k+1)² w⁻¹ X` for `X = P w^{-(k+1)}`, `P ∈ E_k`. -/
theorem dz_w_dzb_secA {k : ℕ} {P : R2} (hP : Lop (k + 1) P = (((k : ℂ) + 1) ^ 2) • P) :
    Dz ((1 + zA * zbA) * Dzb (ev zA zbA P * vA ^ (k + 1))) =
      vA * (-(((k : ℂ) + 1) ^ 2) • (ev zA zbA P * vA ^ (k + 1))) := by
  have h := lop_identity (k + 1) P
  rw [hP, map_smul, smul_mul_assoc] at h
  set Y := Dz ((1 + zA * zbA) * Dzb (ev zA zbA P * vA ^ (k + 1)))
  have hv' : vA * (1 + zA * zbA) = 1 := by rw [mul_comm]; exact hv
  calc Y = vA * ((1 + zA * zbA) * Y) := by rw [← mul_assoc, hv', one_mul]
    _ = _ := by rw [← neg_neg ((1 + zA * zbA) * Y), h, neg_smul]

/-- Pointwise: `∂_z (w ∂_{z̄} secN) = −(k+1)² secN / w`. -/
theorem localDz_w_localDbar_secN {k : ℕ} {P : R2}
    (hP : Lop (k + 1) P = (((k : ℂ) + 1) ^ 2) • P) (z : ℂ) :
    localDz (fun z => wc z * localDbar (secN k P) z) z =
      -(((k : ℂ) + 1) ^ 2) * (wc z)⁻¹ * secN k P z := by
  have h := congrArg (fun Y : SmoothFn => (Y : ℂ → ℂ) z) (dz_w_dzb_secA hP)
  have e : (((1 + zA * zbA) * Dzb (ev zA zbA P * vA ^ (k + 1)) : SmoothFn) : ℂ → ℂ) =
      fun z => wc z * localDbar (secN k P) z := by
    funext w
    rw [Subalgebra.coe_mul, Pi.mul_apply, coe_one_add_zA_zbA, wirt_apply, coe_secA]
    rfl
  simp only at h
  rw [wirt_apply, e] at h
  rw [show localDz (fun z => wc z * localDbar (secN k P) z) z =
    dzCoefficient (fderiv ℝ (fun z => wc z * localDbar (secN k P) z) z) from rfl, h]
  rw [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_smul, Pi.smul_apply, coe_secA]
  change (wc z)⁻¹ * (-(((k : ℂ) + 1) ^ 2) * secN k P z) = _
  ring

/-! ### The spin atlas of `P¹` -/

/-- The spin line atlas `S = O(−1)`. -/
abbrev SX : LineAtlas ProjLine := spinLineAtlas p1Spin
abbrev SP : ComplexFibreFiniteFramePartition SX := spinAnalyticPartition p1Spin
abbrev SA : ComplexFibreSmoothAreaDensity SX := spinAnalyticArea p1Spin p1RoundMetric
abbrev SH : ComplexFibreSmoothLineCoefficientMetric SX := spinAnalyticMetric p1Spin p1RoundMetric
abbrev SSec : Type := ComplexFibreLineEnergySection SX SP SA SH

/-- Chart indices are `Bool`. -/
def sidx : SX.ι → Bool := fun i => i

theorem sidx_inj : Function.Injective sidx := fun _ _ h => h

theorem sx_chart (i : SX.ι) : SX.chart i = p1Chart (sidx i) := rfl

/-- The north index. -/
def sN : SX.ι := false
/-- The south index. -/
def sS : SX.ι := true

theorem sidx_N : sidx sN = false := rfl
theorem sidx_S : sidx sS = true := rfl

theorem sx_coeff {z : ℂ} (hz : z ≠ 0) : SX.coeff sN sS z = -Complex.I * z⁻¹ ^ 1 := by
  rw [pow_one]; exact p1_spinLine_coeff hz

theorem sa_weight (i : SX.ι) (z : ℂ) : SA.weight i z = roundWeight z := rfl

theorem sh_weight (i : SX.ι) (z : ℂ) : SH.weight i z = (1 + ‖z‖ ^ 2) / 2 :=
  p1_spin_metric_weight i z

theorem sa_mul_sh (i : SX.ι) (z : ℂ) : SA.weight i z * SH.weight i z = 2 / (1 + ‖z‖ ^ 2) := by
  rw [sa_weight, sh_weight, roundWeight]
  have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  field_simp; ring

/-! ### The eigen-sections -/

/-- North chart function `√2 P w^{-(k+1)}`. -/
def fNs (k : ℕ) (P : R2) (z : ℂ) : ℂ := (Real.sqrt 2 : ℂ) * secN k P z
/-- South chart function `√2 I · secS`. -/
def fSs (k : ℕ) (P : R2) (w : ℂ) : ℂ := (Real.sqrt 2 : ℂ) * (Complex.I * secS k P w)

theorem fNs_contDiff (k : ℕ) (P : R2) : ContDiff ℝ ∞ (fNs k P) :=
  contDiff_const.mul (contDiff_secN k P)

theorem fSs_contDiff (k : ℕ) (P : R2) : ContDiff ℝ ∞ (fSs k P) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_secS k P))

theorem fNs_rel {k : ℕ} {P : R2} (hP : P ∈ Vk k) :
    ∀ z : ℂ, z ≠ 0 → fNs k P z = SX.coeff sN sS z * fSs k P z⁻¹ := by
  intro z hz
  rw [sx_coeff hz, fNs, fSs, secN_rel hP hz]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The smooth section of `S` with north coefficient `√2 P w^{-(k+1)}`. -/
def spinSec (k : ℕ) (P : R2) (hP : P ∈ Vk k) : SSec :=
  (complexFibreLineEnergySectionEquiv SX SP SA SH).symm
    (mkSec SX sidx sidx_inj sx_chart sN sidx_N sS sidx_S (fNs k P) (fSs k P) (fNs_contDiff k P)
      (fSs_contDiff k P) (fNs_rel hP))

theorem coef_spinSec (k : ℕ) (P : R2) (hP : P ∈ Vk k) :
    coef SX (complexFibreLineEnergySectionEquiv SX SP SA SH (spinSec k P hP)) sN = fNs k P := by
  rw [spinSec, LinearEquiv.apply_symm_apply]
  exact coef_mkSec SX sidx sidx_inj sx_chart sN sidx_N sS sidx_S _ _ _ _ _

theorem contDiff_w_localDbar_secN (k : ℕ) (P : R2) :
    ContDiff ℝ ∞ fun z => wc z * localDbar (secN k P) z :=
  contDiff_wc.mul (contDiff_coeff_fderiv dbarCoefficient (contDiff_secN k P))

/-- **Eigen-sections**: for `P ∈ E_k`, `⟪∂̄s, ∂̄v⟫ = ((k+1)²/4) ⟪s, v⟫`. -/
theorem spinSec_eigen {k : ℕ} {P : R2} (hPV : P ∈ Vk k)
    (hP : Lop (k + 1) P = (((k : ℂ) + 1) ^ 2) • P) (v : SSec) :
    ⟪complexFibreLineL2SmoothDbar SX SP SH SA (spinSec k P hPV),
        complexFibreLineL2SmoothDbar SX SP SH SA v⟫_ℂ =
      ((((k : ℝ) + 1) ^ 2 / 4 : ℝ) : ℂ) * ⟪complexFibreLineL2Embedding SX SP SA SH (spinSec k P hPV),
        complexFibreLineL2Embedding SX SP SA SH v⟫_ℂ := by
  refine eigen_pairing SX sidx sidx_inj sx_chart SP sN sidx_N SA SH sS sidx_S (-Complex.I) 1
    (fun z hz => sx_coeff hz) (by simp) le_rfl _ _ ?_ v
  intro z
  set S := complexFibreLineEnergySectionEquiv SX SP SA SH (spinSec k P hPV)
  have hcoef := coef_spinSec k P hPV
  set g : ℂ → ℂ := fun z => ((Real.sqrt 2 : ℂ) / 2) * (wc z * localDbar (secN k P) z)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (contDiff_w_localDbar_secN k P)
  have hfun : (fun z => (SH.weight sN z : ℂ) * star (dbarc SX S sN z)) = fun z => star (g z) := by
    funext w
    rw [dbarc_eq_localDbar SX sidx sx_chart S sN w, hcoef,
      show fNs k P = fun z => (Real.sqrt 2 : ℂ) * secN k P z from rfl,
      localDbar_const_mul _ ((contDiff_secN k P).differentiable (by simp) w), sh_weight]
    simp only [g, star_mul', Complex.star_def, Complex.conj_ofReal, wc, map_div₀, map_ofNat]
    push_cast; ring
  rw [hfun, localDbar_star (hg.differentiable (by simp) z), localDz_const_mul _
    ((contDiff_w_localDbar_secN k P).differentiable (by simp) z), localDz_w_localDbar_secN hP z,
    hcoef, sa_mul_sh]
  simp only [fNs, star_mul', star_neg, star_inv₀, star_pow, Complex.star_def, Complex.conj_ofReal, wc,
    map_div₀, map_ofNat, map_add, map_one, map_natCast]
  have hw : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := wc_ne_zero z
  push_cast at hw ⊢
  field_simp
  ring

/-! ### The map to `L2S` -/

theorem memLp_PhiS (s : SSec) :
    MemLp (fun z => ((Real.sqrt 2)⁻¹ : ℂ) *
      coef SX (complexFibreLineEnergySectionEquiv SX SP SA SH s) sN z) 2 muS := by
  set f := coef SX (complexFibreLineEnergySectionEquiv SX SP SA SH s) sN
  have hc : Continuous fun z => ((Real.sqrt 2)⁻¹ : ℂ) * f z :=
    continuous_const.mul (coef_contDiff SX sidx sx_chart _ sN).continuous
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable, muS,
    integrable_withDensity_iff_integrable_smul measurable_dens]
  have hi := (integrable_inner_density SX sidx sidx_inj sx_chart sN sidx_N SA SH SP
    (complexFibreLineEnergySectionEquiv SX SP SA SH s)
    (complexFibreLineEnergySectionEquiv SX SP SA SH s)).norm
  refine hi.congr (ae_of_all _ fun z => ?_)
  simp only
  rw [NNReal.smul_def, dens_coe, smul_eq_mul, sa_mul_sh, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, norm_star, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change _ = 4 / (1 + ‖z‖ ^ 2) * _
  ring

/-- `Φ s = coef s / √2 ∈ L2S`. -/
def PhiS (s : SSec) : L2S := (memLp_PhiS s).toLp _

theorem inner_PhiS (s s' : SSec) :
    ⟪PhiS s, PhiS s'⟫_ℂ = ⟪complexFibreLineL2Embedding SX SP SA SH s,
      complexFibreLineL2Embedding SX SP SA SH s'⟫_ℂ := by
  rw [PhiS, PhiS, inner_toLp, integral_muS, inner_emb SX sidx sidx_inj sx_chart SP sN sidx_N SA SH]
  congr 1; funext z
  rw [sa_mul_sh]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.star_def]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hw : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := wc_ne_zero z
  change ((4 / wr z : ℝ) : ℂ) * _ = _
  rw [wr]
  push_cast at hw ⊢
  field_simp
  linear_combination (-2 * conj (coef SX (complexFibreLineEnergySectionEquiv SX SP SA SH s) sN z) *
    coef SX (complexFibreLineEnergySectionEquiv SX SP SA SH s') sN z) * hs

/-! ### The Hilbert basis -/

/-- The eigen-polynomial of `spinBasis x`. -/
def spinPoly (x : Σ k : ℕ, Fin (2 * (k + 1))) : R2 := (Esp_eigen (spinBasis_mem x)).choose

theorem spinPoly_mem (x : Σ k : ℕ, Fin (2 * (k + 1))) : spinPoly x ∈ E x.1 :=
  (Esp_eigen (spinBasis_mem x)).choose_spec.choose

theorem spinPoly_Vk (x : Σ k : ℕ, Fin (2 * (k + 1))) : spinPoly x ∈ Vk x.1 :=
  E_le_Vk _ (spinPoly_mem x)

theorem spinPoly_lop (x : Σ k : ℕ, Fin (2 * (k + 1))) :
    Lop (x.1 + 1) (spinPoly x) = (((x.1 : ℂ) + 1) ^ 2) • spinPoly x :=
  (Esp_eigen (spinBasis_mem x)).choose_spec.choose_spec.1

theorem spinBasis_eq (x : Σ k : ℕ, Fin (2 * (k + 1))) :
    spinBasis x = (memLp_sec (spinPoly_Vk x)).toLp _ :=
  (Esp_eigen (spinBasis_mem x)).choose_spec.choose_spec.2

/-- The eigen-section of `spinBasis x`. -/
def spinSecB (x : Σ k : ℕ, Fin (2 * (k + 1))) : SSec := spinSec x.1 (spinPoly x) (spinPoly_Vk x)

theorem PhiS_spinSecB (x : Σ k : ℕ, Fin (2 * (k + 1))) : PhiS (spinSecB x) = spinBasis x := by
  rw [spinBasis_eq, PhiS]
  apply MemLp.toLp_congr
  refine ae_of_all _ fun z => ?_
  simp only [spinSecB]
  rw [coef_spinSec, fNs, secN_eq_sec, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', Complex.ofReal_one,
    one_mul]

theorem spinSecB_orthonormal :
    Orthonormal ℂ fun x => complexFibreLineL2Embedding SX SP SA SH (spinSecB x) := by
  classical
  have h := spinBasis.orthonormal
  rw [orthonormal_iff_ite] at h ⊢
  intro x y
  rw [← inner_PhiS, PhiS_spinSecB, PhiS_spinSecB]
  exact h x y

theorem spinSecB_closure :
    (Submodule.span ℂ (Set.range fun x =>
      complexFibreLineL2Embedding SX SP SA SH (spinSecB x))).topologicalClosure = ⊤ := by
  apply closure_span_transfer (complexFibreLineL2Embedding SX SP SA SH)
    (complexFibreLineL2Embedding_denseRange SX SP SA SH) PhiS inner_PhiS spinSecB
    spinSecB_orthonormal
  intro h hh
  simp only [PhiS_spinSecB] at hh
  have hr : spinBasis.repr h = 0 := by
    ext x
    rw [HilbertBasis.repr_apply_apply, hh x]
    rfl
  exact (LinearIsometryEquiv.map_eq_zero_iff spinBasis.repr).mp hr

/-- **The Hilbert basis of AtlasPort's `L²(S)`** made of the eigen-sections. -/
def p1SpinBasis : HilbertBasis (Σ k : ℕ, Fin (2 * (k + 1))) ℂ (ComplexFibreLineL2 SX SP SA SH) :=
  HilbertBasis.mk spinSecB_orthonormal spinSecB_closure.ge

theorem coe_p1SpinBasis :
    ⇑p1SpinBasis = fun x => complexFibreLineL2Embedding SX SP SA SH (spinSecB x) :=
  HilbertBasis.coe_mk _ _

theorem resolvent_p1SpinBasis (x : Σ k : ℕ, Fin (2 * (k + 1))) :
    complexFibreIntegratedWeakResolvent SX SP SA SH (p1SpinBasis x) =
      (((1 + sphereSpinorEigenvalue x / 4)⁻¹ : ℝ) : ℂ) • p1SpinBasis x := by
  rw [coe_p1SpinBasis]
  have h := TorusSpectrum.resolvent_smooth_eigen SX SP SA SH (spinSecB x)
    (lam := ((x.1 : ℝ) + 1) ^ 2 / 4) (by positivity)
    (spinSec_eigen (spinPoly_Vk x) (spinPoly_lop x))
  simpa [sphereSpinorEigenvalue] using h

/-- **`P1SpinSpectrumIdentification`, proved.** -/
theorem p1SpinSpectrumIdentification : P1SpinSpectrumIdentification := by
  have h := TorusSpectrum.positiveSpectrumMatch_of_hilbertBasis SX SP SA SH p1SpinBasis
    sphereSpinorEigenvalue (by norm_num : (0 : ℝ) < 4) resolvent_p1SpinBasis
  obtain ⟨e, he⟩ := h
  have hpos : ∀ x : SphereSpinorIndex, sphereSpinorEigenvalue x ≠ 0 := fun x => by
    unfold sphereSpinorEigenvalue; positivity
  refine ⟨e.trans (Equiv.subtypeUnivEquiv hpos), fun i => ?_⟩
  rw [he i]
  rfl

end ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum
