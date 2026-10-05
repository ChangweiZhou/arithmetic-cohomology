module
public import RequestProject.Parshin.Ramification.Height
public import RequestProject.Parshin.DiskEvaluation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Matrix.PosDef

/-! # Whole-orbit disk mass and annular mass
Standard geometric inputs identify the disjoint domains with Hodge energy.
The four copies of disk energy, annulus integral, root substitutions, product
of orthogonal blocks and logarithmic comparison are proved here.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexOrder
open MeasureTheory
namespace ArithCoh.Parshin.Ramification

theorem four_sheet_disk_mass {r : ℝ} (hr : 0 < r) (f : Fin 4 → ℂ → ℂ)
    (hhol : ∀ s, DiffContOnCl ℂ (f s) (Metric.ball 0 r)) (value : ℝ)
    (hvalue : ∀ s, ‖f s 0‖^2 = value) :
    4*Real.pi*r^2*value ≤ ∑ s, radialDiskEnergy (f s) 0 r := by
  have hs := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset (Fin 4))) =>
    holomorphic_radial_energy_local hr (hhol s))
  simp_rw [hvalue] at hs
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] using hs

/-- Open-disk holomorphicity supplies continuity only on strictly smaller
closed disks. No regularity at the outer branch-point boundary is required. -/
theorem holomorphic_smaller_disk {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hr : 0 < r) (hsmall : r < R)
    (hhol : DifferentiableOn ℂ f (Metric.ball c R)) :
    DiffContOnCl ℂ f (Metric.ball c r) := by
  refine ⟨hhol.mono (Metric.ball_subset_ball hsmall.le),?_⟩
  exact hhol.continuousOn.mono
    (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hsmall))

/-- The limiting disk bound uses global mass domination for each strict
subdisk. Only the explicit quadratic lower bound is passed to the limit;
no convergence of potentially singular boundary coefficients is assumed. -/
theorem four_sheet_disk_mass_open {r mass : ℝ} (hr : 0 < r) (f : Fin 4 → ℂ → ℂ)
    (hhol : ∀ s,DifferentiableOn ℂ (f s) (Metric.ball 0 r)) (value : ℝ)
    (hvalue : ∀ s,‖f s 0‖^2 = value)
    (hmass : ∀ ρ,0 < ρ → ρ < r → (∑ s,radialDiskEnergy (f s) 0 ρ) ≤ mass) :
    4*Real.pi*r^2*value ≤ mass := by
  have hs : ∀ ρ ∈ Set.Ioo (0:ℝ) r,4*Real.pi*ρ^2*value ≤ mass := by
    intro ρ hρ
    exact (four_sheet_disk_mass hρ.1 f
      (fun s => holomorphic_smaller_disk hρ.1 hρ.2 (hhol s)) value hvalue).trans
      (hmass ρ hρ.1 hρ.2)
  exact le_on_closure hs (by fun_prop) continuousOn_const
    (by rw [closure_Ioo hr.ne]; exact ⟨hr.le,le_rfl⟩)

theorem annulus_residue_mass {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (residue : ℝ) :
    (∫ t in r..R, 2*Real.pi*residue^2/t) =
      2*Real.pi*residue^2*Real.log (R/r) := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hr hR]
  rw [div_eq_mul_inv]

theorem frey_annulus_mass {k : ℝ} (hk : 0 < k) :
    4*(∫ t in (2*k)..(1/2:ℝ), 2*Real.pi/(9/4*t)) =
      32*Real.pi/9*Real.log (1/(4*k)) := by
  have hf : (fun t : ℝ => 2*Real.pi/(9/4*t)) = fun t => (8*Real.pi/9)*t⁻¹ := by
    funext t
    simp [div_eq_mul_inv]
    ring
  rw [hf,intervalIntegral.integral_const_mul,integral_inv_of_pos (by positivity) (by norm_num)]
  have he : (1/2:ℝ)/(2*k) = 1/(4*k) := by ring
  rw [he]
  ring

/-- Substitution of the two fourth-root norms in the summed theta3 disks. -/
theorem scalar_disk_prefactor {k u v : ℝ} (hk : 0 < k) (hh : k ≤ 1/2)
    (hu4 : u^4 = 2*k^2*(1+k)) (hv4 : v^4 = 2*(2-k)) :
    4*Real.pi*k^2/u^4+4*Real.pi/v^4 = 6*Real.pi/P k := by
  rw [hu4,hv4]
  unfold P
  field_simp [show 1+k ≠ 0 by linarith,show 2-k ≠ 0 by linarith]
  <;> ring

theorem annulus_gain_factor {k : ℝ} (hk : 0 < k) (hh : k ≤ 1/2) :
    6*Real.pi/P k+32*Real.pi/9*max 0 (Real.log (1/(4*k))) = 6*Real.pi/P k*gain k := by
  have hp := P_pos hk hh
  unfold gain
  field_simp
  <;> ring

/-- The actual orthogonal-character decomposition is a standard Hodge input.
Only products of distinct blocks are used; domain mass is not duplicated. -/
theorem block_gram_bound {k blockDet scalar fullDet : ℝ} (hk : 0 < k) (hh : k ≤ 1/2)
    (hblock : fullDet = blockDet*scalar)
    (hminus : 2*Real.pi^2*(2+k)^2/(k*P k*Real.sqrt (P k)) ≤ blockDet)
    (hscalar : 6*Real.pi/P k+32*Real.pi/9*max 0 (Real.log (1/(4*k))) ≤ scalar) :
    12*Real.pi^3*(2+k)^2/(k*(P k)^2*Real.sqrt (P k))*gain k ≤ fullDet := by
  have hp := P_pos hk hh
  have hgain : 0 < gain k := lt_of_lt_of_le (by norm_num) (gain_ge_one hk hh)
  rw [annulus_gain_factor hk hh] at hscalar
  have hm := mul_le_mul hminus hscalar (by positivity : 0 ≤ 6*Real.pi/P k*gain k)
    (le_trans (by positivity) hminus)
  rw [hblock]
  convert hm using 1
  field_simp
  <;> ring

/-- Exact log of the determinant threshold, using sqrt P = P^(1/2).
All terms are positive on the relevant interval. -/
theorem log_gram_threshold {k : ℝ} (hk : 0 < k) (hh : k ≤ 1/2) :
    Real.log (12*Real.pi^3*(2+k)^2/(k*(P k)^2*Real.sqrt (P k))*gain k) =
      Real.log 12+3*Real.log Real.pi+2*Real.log (2+k)-Real.log k-
      5/2*Real.log (P k)+Real.log (gain k) := by
  have hp := P_pos hk hh
  have hg : 0 < gain k := lt_of_lt_of_le (by norm_num) (gain_ge_one hk hh)
  rw [Real.log_mul (by positivity) (ne_of_gt hg),Real.log_div (by positivity) (by positivity)]
  have hnum : Real.log (12*Real.pi^3*(2+k)^2) =
      Real.log 12+3*Real.log Real.pi+2*Real.log (2+k) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow]
    norm_num
  have hden : Real.log (k*(P k)^2*Real.sqrt (P k)) = Real.log k+5/2*Real.log (P k) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (ne_of_gt hk) (by positivity),
      Real.log_pow,Real.log_sqrt hp.le]
    norm_num
    ring
  rw [hnum,hden]
  ring

theorem arch_from_gram {k D : ℝ} (hk : 0 < k) (hh : k ≤ 1/2)
    (hG : 12*Real.pi^3*(2+k)^2/(k*(P k)^2*Real.sqrt (P k))*gain k ≤ D) :
    -1/2*Real.log D ≤ 1/2*Real.log k+arch k-1/2*Real.log (gain k) := by
  have hp := P_pos hk hh
  have hg : 0 < gain k := lt_of_lt_of_le (by norm_num) (gain_ge_one hk hh)
  have hl := Real.log_le_log (by positivity :
    0 < 12*Real.pi^3*(2+k)^2/(k*(P k)^2*Real.sqrt (P k))*gain k) hG
  rw [log_gram_threshold hk hh] at hl
  unfold arch
  linarith

/-- Disk rows (1,-k) and (1,2), with all four sheets in their weights. -/
def twoDiskGram (k w₀ w₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((w₀+w₁ : ℝ):ℂ),((-k*w₀+2*w₁ : ℝ):ℂ);((-k*w₀+2*w₁ : ℝ):ℂ),((k^2*w₀+4*w₁ : ℝ):ℂ)]

theorem two_disk_gram_det (k w₀ w₁ : ℝ) :
    (twoDiskGram k w₀ w₁).det = ((w₀*w₁*(k+2)^2 : ℝ):ℂ) := by
  simp [twoDiskGram,Matrix.det_fin_two]
  push_cast
  ring

/-- Determinant comparison is proved, rather than accepting the resulting
Frey block determinant bound as an analytic input. The positive remainder
is the standard disjoint-domain restriction interface. -/
theorem two_disk_gram_monotone (k w₀ w₁ : ℝ)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (D : Matrix (Fin 2) (Fin 2) ℂ)
    (hD : D.PosSemidef) :
    w₀*w₁*(k+2)^2 ≤ (twoDiskGram k w₀ w₁+D).det.re := by
  have hd := hD.det_nonneg
  have hq₀ := hD.re_dotProduct_nonneg ![(k:ℂ),1]
  have hq₁ := hD.re_dotProduct_nonneg ![(-2:ℂ),1]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Complex.mul_re,
    Complex.mul_im] at hq₀ hq₁
  have hid : (twoDiskGram k w₀ w₁+D).det.re = w₀*w₁*(k+2)^2+D.det.re+
      w₀*(k^2*(D 0 0).re+k*(D 0 1).re+k*(D 1 0).re+(D 1 1).re)+
      w₁*(4*(D 0 0).re-2*(D 0 1).re-2*(D 1 0).re+(D 1 1).re) := by
    simp [twoDiskGram,Matrix.det_fin_two,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im]
    ring
  rw [hid]
  have hp₀ := mul_nonneg hw₀ hq₀
  have hq₁' : 0 ≤ 4*(D 0 0).re-2*(D 0 1).re-2*(D 1 0).re+(D 1 1).re := by linarith
  have hp₁ := mul_nonneg hw₁ hq₁'
  have hdre : 0 ≤ D.det.re := hd.1
  nlinarith


theorem fourth_root_product_sixth {k u v : ℝ} (hk : 0 < k) (hh : k ≤ 1/2)
    (hu : 0 < u) (hv : 0 < v)
    (hu4 : u^4 = 2*k^2*(1+k)) (hv4 : v^4 = 2*(2-k)) :
    u^6*v^6 = 8*k^3*P k*Real.sqrt (P k) := by
  have hp := P_pos hk hh
  have h4 : (u*v)^4 = (2*k)^2*P k := by
    rw [mul_pow,hu4,hv4]
    unfold P
    ring
  have h2 : (u*v)^2 = 2*k*Real.sqrt (P k) := by
    have he := congrArg Real.sqrt h4
    rw [show (u*v)^4 = ((u*v)^2)^2 by ring,Real.sqrt_sq_eq_abs,
      abs_of_nonneg (sq_nonneg (u*v)),Real.sqrt_mul (sq_nonneg (2*k)),
      Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : 0 < 2*k)] at he
    exact he
  calc
    u^6*v^6 = (u*v)^4*(u*v)^2 := by ring
    _ = ((2*k)^2*P k)*(2*k*Real.sqrt (P k)) := by rw [h4,h2]
    _ = _ := by ring

/-- Root normalization and the proven matrix comparison supply the
previously separate minus-character block inequality. -/
theorem frey_minus_from_disks {k u v : ℝ} (hk : 0 < k) (hh : k ≤ 1/2)
    (hu : 0 < u) (hv : 0 < v)
    (hu4 : u^4 = 2*k^2*(1+k)) (hv4 : v^4 = 2*(2-k))
    (D : Matrix (Fin 2) (Fin 2) ℂ) (hD : D.PosSemidef) :
    2*Real.pi^2*(2+k)^2/(k*P k*Real.sqrt (P k)) ≤
      (twoDiskGram k (4*Real.pi*k^2/u^6) (4*Real.pi/v^6)+D).det.re := by
  have hc := two_disk_gram_monotone k (4*Real.pi*k^2/u^6) (4*Real.pi/v^6)
    (by positivity) (by positivity) D hD
  have he : (4*Real.pi*k^2/u^6)*(4*Real.pi/v^6)*(k+2)^2 =
      2*Real.pi^2*(2+k)^2/(k*P k*Real.sqrt (P k)) := by
    have h6 := fourth_root_product_sixth hk hh hu hv hu4 hv4
    have hp := P_pos hk hh
    field_simp
    nlinarith [h6]
  rw [he] at hc
  exact hc

theorem annulus_cubic_upper {r k : ℝ} (hr : 0 ≤ r) (hhalf : r ≤ 1/2)
    (hk : 0 ≤ k) (hinner : 2*k ≤ r) : r*(r+1)*(r+k) ≤ 9/4*r^2 := by
  have h₁ : r+1 ≤ 3/2 := by linarith
  have h₂ : r+k ≤ 3/2*r := by linarith
  calc
    r*(r+1)*(r+k) ≤ r*(3/2)*(3/2*r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ hr) h₂ (by positivity) (by positivity)
    _ = _ := by ring


def annulusLowerMass (k : ℝ) := if k < 1/4 then
  4*(∫ t in (2*k)..(1/2:ℝ),2*Real.pi/(9/4*t)) else 0

theorem annulus_lower_mass_formula {k : ℝ} (hk : 0 < k) :
    annulusLowerMass k = 32*Real.pi/9*max 0 (Real.log (1/(4*k))) := by
  unfold annulusLowerMass
  split_ifs with ha
  · have hx : 1 ≤ 1/(4*k) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hl := Real.log_nonneg hx
    rw [frey_annulus_mass hk,max_eq_right hl]
  · have hx : 1/(4*k) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hl := Real.log_nonpos (by positivity : 0 ≤ 1/(4*k)) hx
    rw [max_eq_left hl]
    ring

/-- The two open disks are exhausted simultaneously, so their masses
remain disjoint in every estimate. Boundary branch points are allowed. -/
theorem scalar_from_disks_annulus {k u v scalar : ℝ} (hk : 0 < k) (hh : k ≤ 1/2)
    (hu4 : u^4 = 2*k^2*(1+k)) (hv4 : v^4 = 2*(2-k))
    (f₀ f₁ : Fin 4 → ℂ → ℂ)
    (hhol₀ : ∀ s,DifferentiableOn ℂ (f₀ s) (Metric.ball 0 k))
    (hhol₁ : ∀ s,DifferentiableOn ℂ (f₁ s) (Metric.ball 0 1))
    (hval₀ : ∀ s,‖f₀ s 0‖^2 = 1/u^4) (hval₁ : ∀ s,‖f₁ s 0‖^2 = 1/v^4)
    (hrestriction : ∀ r₀ r₁,0 < r₀ → r₀ < k → 0 < r₁ → r₁ < 1 →
      (∑ s,radialDiskEnergy (f₀ s) 0 r₀)+
      (∑ s,radialDiskEnergy (f₁ s) 0 r₁)+annulusLowerMass k ≤ scalar) :
    6*Real.pi/P k+32*Real.pi/9*max 0 (Real.log (1/(4*k))) ≤ scalar := by
  have hsmall : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      4*Real.pi*(t*k)^2*(1/u^4)+4*Real.pi*t^2*(1/v^4)+annulusLowerMass k ≤ scalar := by
    intro t ht
    have htk : 0 < t*k := mul_pos ht.1 hk
    have htksmall : t*k < k := by nlinarith [mul_pos (sub_pos.mpr ht.2) hk]
    have h₀ := four_sheet_disk_mass htk f₀
      (fun s => holomorphic_smaller_disk htk htksmall (hhol₀ s)) (1/u^4) hval₀
    have h₁ := four_sheet_disk_mass ht.1 f₁
      (fun s => holomorphic_smaller_disk ht.1 ht.2 (hhol₁ s)) (1/v^4) hval₁
    have hg := hrestriction (t*k) t htk htksmall ht.1 ht.2
    linarith
  have hlim := le_on_closure hsmall (by fun_prop) continuousOn_const
    (x := (1:ℝ)) (by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; exact ⟨by norm_num,le_rfl⟩)
  have he : 4*Real.pi*k^2*(1/u^4)+4*Real.pi*(1:ℝ)^2*(1/v^4) = 6*Real.pi/P k := by
    convert scalar_disk_prefactor hk hh hu4 hv4 using 1 <;> ring
  simp only [one_mul,one_pow,mul_one] at hlim he
  rw [he,annulus_lower_mass_formula hk] at hlim
  exact hlim

end ArithCoh.Parshin.Ramification
