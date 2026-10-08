import RequestProject.Parshin.PrymDoubleConicPell.Noether
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.PrymAllRational

/-- The Noether normalization constant is retained, and the correlated
logarithmic terms cancel exactly. No bound on W is a hypothesis. -/
theorem correlated_noether_error {H L h W D delta constant Ch CD CF : ℝ}
    (hNoether : 12*h = W+D+delta+constant)
    (hh : |h-(3*H-(1/2:ℝ)*Real.log L)| ≤ Ch)
    (hd : |D-(26*H-L)| ≤ CD)
    (hf : |delta-((11/9:ℝ)*L-6*Real.log L)| ≤ CF) :
    |9*W-2*D-38*H| ≤ 108*Ch+11*CD+9*CF+9*|constant| := by
  obtain ⟨hhl,hhu⟩ := abs_le.mp hh
  obtain ⟨hdl,hdu⟩ := abs_le.mp hd
  obtain ⟨hfl,hfu⟩ := abs_le.mp hf
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le constant,le_abs_self constant]

theorem uniform_seven_thirds {H W D Clow Ccorr : ℝ}
    (hlow : 2*H-Clow ≤ D) (hcorr : |9*W-2*D-38*H| ≤ Ccorr) :
    W ≤ (7/3:ℝ)*D+(19*Clow+Ccorr)/9 := by
  have h := (abs_le.mp hcorr).2
  linarith

theorem corrected_prym_bound {W D C Cbar : ℝ}
    (hW : W ≤ (7/3:ℝ)*D+C) (hRR : 12*Cbar=7*W-5*D) :
    Cbar ≤ (17/18:ℝ)*D+(7/12:ℝ)*C := by linarith

theorem raw_corrected_prym_bound {W D C degree : ℝ}
    (hW : W ≤ (7/3:ℝ)*D+C) (hRR : degree=441*W-315*D) :
    degree ≤ 714*D+441*C := by linarith

/-- Reusable fixed-pencil criterion with an independently proved lower
bound. The frozen polynomial package supplies this premise with r=2. -/
theorem general_correlated_error {a N H L h W D delta constant Ch CD CF : ℝ}
    (hNoether : 12*h=W+D+delta+constant)
    (hh : |h-(a*H-(1/2:ℝ)*Real.log L)| ≤ Ch)
    (hd : |D-(N*H-L)| ≤ CD)
    (hf : |delta-((11/9:ℝ)*L-6*Real.log L)| ≤ CF) :
    |9*W-2*D-(108*a-11*N)*H| ≤ 108*Ch+11*CD+9*CF+9*|constant| := by
  obtain ⟨hhl,hhu⟩ := abs_le.mp hh
  obtain ⟨hdl,hdu⟩ := abs_le.mp hd
  obtain ⟨hfl,hfu⟩ := abs_le.mp hf
  apply abs_le.mpr
  constructor <;> nlinarith [neg_abs_le constant,le_abs_self constant]

theorem general_uniform_coefficient {m r H W D Clow Ccorr : ℝ}
    (hr : 0 < r) (hm : 0 ≤ m)
    (hlow : r*H-Clow ≤ D) (hcorr : |9*W-2*D-m*H| ≤ Ccorr) :
    W ≤ ((2+m/r)/9)*D+((m/r)*Clow+Ccorr)/9 := by
  have hmul := mul_le_mul_of_nonneg_left hlow (div_nonneg hm hr.le)
  have he : (m/r)*(r*H)=m*H := by field_simp
  have h := (abs_le.mp hcorr).2
  rw [mul_sub,he] at hmul
  nlinarith

theorem coefficient_three_threshold {m r : ℝ} (hr : 0 < r)
    (hthreshold : m/25 ≤ r) : (2+m/r)/9 ≤ (3:ℝ) := by
  have hm : m ≤ 25*r := by linarith
  have hdiv : m/r ≤ 25 := (div_le_iff₀ hr).mpr (by nlinarith)
  linarith

theorem nonpositive_hodge_coefficient {m H W D Ccorr : ℝ}
    (hm : m ≤ 0) (hH : 0 ≤ H) (hcorr : |9*W-2*D-m*H| ≤ Ccorr) :
    W ≤ (2/9:ℝ)*D+Ccorr/9 := by
  have h := (abs_le.mp hcorr).2
  have hp := mul_nonpos_of_nonpos_of_nonneg hm hH
  linarith

/-- Recover the two slopes directly from the same correlated identity. -/
theorem ratio_from_correlated_error {X : Type*} {l : Filter X}
    {H W D : X → ℝ} {d CD CC : ℝ} (hH : Tendsto H l atTop)
    (hd : d ≠ 0) (hD : ∀ x, |D x-d*H x| ≤ CD)
    (hCorr : ∀ x, |9*W x-2*D x-38*H x| ≤ CC) :
    Tendsto (fun x => W x/D x) l (𝓝 ((2*d+38)/(9*d))) := by
  have hW x : |W x-((2*d+38)/9)*H x| ≤ (CC+2*CD)/9 := by
    obtain ⟨hdl,hdu⟩ := abs_le.mp (hD x)
    obtain ⟨hcl,hcu⟩ := abs_le.mp (hCorr x)
    apply abs_le.mpr
    constructor <;> nlinarith
  have ht := ArithCoh.Parshin.Transition.bounded_ratio_limit hH hd hW hD
  convert ht using 1 <;> field_simp

theorem compact_ratio_from_correlated_error {X : Type*} {l : Filter X}
    {H W D L : X → ℝ} {CL CD CC : ℝ} (hH : Tendsto H l atTop)
    (hL : ∀ x, |L x| ≤ CL)
    (hD : ∀ x, |D x-(26*H x-L x)| ≤ CD)
    (hCorr : ∀ x, |9*W x-2*D x-38*H x| ≤ CC) :
    Tendsto (fun x => W x/D x) l (𝓝 (5/13:ℝ)) := by
  have hd x : |D x-26*H x| ≤ CD+CL := by
    obtain ⟨hdl,hdu⟩ := abs_le.mp (hD x)
    obtain ⟨hll,hlu⟩ := abs_le.mp (hL x)
    apply abs_le.mpr
    constructor <;> linarith
  convert ratio_from_correlated_error hH (by norm_num : (26:ℝ) ≠ 0) hd hCorr using 1
  norm_num

end ArithCoh.Parshin.PrymAllRational
