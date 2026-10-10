import RequestProject.Parshin.IterationThirtySeven.IntegralJ
import Mathlib.RingTheory.Valuation.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyEight
open ArithCoh.Parshin.IterationThirtySeven
variable {K : Type*} [Field K] [CharZero K]

def branchQuadratic (l : K) := 1-l+l^2

theorem positive_cusp_values (v : AddValuation K (WithTop ℚ)) {l : K} {a : ℚ}
    (hl : v l=(a:WithTop ℚ)) (ha : 0<a) :
    v (1-l)=0 ∧ v (branchQuadratic l)=0 := by
  have hb : v (1-l)=0 := by
    rw [v.map_sub_eq_of_lt_left (by rw [v.map_one,hl];exact_mod_cast ha),v.map_one]
  refine ⟨hb,?_⟩
  unfold branchQuadratic
  rw [v.map_add_eq_of_lt_left (by
    rw [hb,v.map_pow,hl,←WithTop.coe_nsmul]
    exact_mod_cast (by simpa only [nsmul_eq_mul] using (show (0:ℚ)<2*a by linarith))),hb]

theorem negative_cusp_values (v : AddValuation K (WithTop ℚ)) {l : K} {a : ℚ}
    (hl : v l=(a:WithTop ℚ)) (ha : a<0) :
    v (1-l)=(a:WithTop ℚ) ∧ v (branchQuadratic l)=((2*a:ℚ):WithTop ℚ) := by
  have hb : v (1-l)=(a:WithTop ℚ) := by
    rw [v.map_sub_eq_of_lt_right (by rw [v.map_one,hl];exact_mod_cast ha),hl]
  refine ⟨hb,?_⟩
  unfold branchQuadratic
  rw [v.map_add_eq_of_lt_right (by
    rw [hb,v.map_pow,hl,←WithTop.coe_nsmul]
    exact_mod_cast (by simpa only [nsmul_eq_mul] using (show 2*a<a by linarith))),
    v.map_pow,hl,←WithTop.coe_nsmul]
  congr 1

theorem branch_quadratic_one_sub (l : K) :
    branchQuadratic (1-l)=branchQuadratic l := by unfold branchQuadratic;ring

theorem normalized_256 (v : AddValuation K (WithTop ℚ)) (h2 : v 2=1) : v 256=8 := by
  rw [show (256:K)=2^8 by norm_num,v.map_pow,h2]
  change (8:ℕ) • ((1:ℚ):WithTop ℚ)=((8:ℚ):WithTop ℚ)
  rw [←WithTop.coe_nsmul]
  norm_num

/-- The valuation equation is derived from the actual Legendre rational
function, not supplied as a numerical hypothesis. -/
theorem legendre_valuation_equation (v : AddValuation K (WithTop ℚ))
    {l : K} (h0 : l≠0) (h1 : l≠1) (h2 : v 2=1) (hJ : v (legendreJ l)=0)
    {a b c : ℚ} (ha : v l=(a:WithTop ℚ))
    (hb : v (1-l)=(b:WithTop ℚ)) (hc : v (branchQuadratic l)=(c:WithTop ℚ)) :
    8+3*c=2*a+2*b := by
  have hd : l^2*(1-l)^2≠0 :=
    mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.mpr h1.symm))
  have he : legendreJ l*(l^2*(1-l)^2)=256*(branchQuadratic l)^3 := by
    unfold legendreJ branchQuadratic
    exact div_mul_cancel₀ _ hd
  have hv := congrArg (fun x=>v x) he
  simp only [v.map_mul,v.map_pow,hJ,normalized_256 v h2,ha,hb,hc,zero_add,
    ←WithTop.coe_nsmul,←WithTop.coe_add] at hv
  rw [←WithTop.coe_ofNat,←WithTop.coe_add] at hv
  exact_mod_cast hv.symm

theorem legendre_unit_avoids_cusps (v : AddValuation K (WithTop ℚ))
    {l : K} (hJ : v (legendreJ l)=0) : l≠0 ∧ l≠1 := by
  constructor
  · intro he;rw [he] at hJ;simp [legendreJ] at hJ
  · intro he;rw [he] at hJ;simp [legendreJ] at hJ

/-- Exact trichotomy over any characteristic-zero field with a genuine
Q-valued additive valuation normalized at 2. This applies uniformly once a
normalized valuation on the chosen extension is provided. -/
theorem dyadic_cross_ratio_rigidity (v : AddValuation K (WithTop ℚ))
    {l : K} (h0 : l≠0) (h1 : l≠1) (h2 : v 2=1) (hJ : v (legendreJ l)=0) :
    (v l=4 ∧ v (1-l)=0) ∨ (v l=0 ∧ v (1-l)=4) ∨
      (v l=(-4:ℚ) ∧ v (1-l)=(-4:ℚ)) := by
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr h0)
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp
    ((v.ne_top_iff).mpr (sub_ne_zero.mpr h1.symm))
  have hq : branchQuadratic l≠0 := by
    intro he
    have hj0 : legendreJ l=0 := by
      change 1-l+l^2=0 at he
      simp [legendreJ,he]
    rw [hj0,v.map_zero] at hJ
    exact WithTop.top_ne_coe hJ
  obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hq)
  have he := legendre_valuation_equation v h0 h1 h2 hJ ha.symm hb.symm hc.symm
  rcases lt_trichotomy a 0 with hneg | hz | hpos
  · have hv := negative_cusp_values v ha.symm hneg
    have hba : b=a := by exact_mod_cast hb.trans hv.1
    have hca : c=2*a := by exact_mod_cast hc.trans hv.2
    have hav : a=-4 := by linarith
    right;right
    simpa [←ha,←hb,hav,hba]
  · have hbl : 0≤b := by
      have ht := v.map_sub 1 l
      rw [v.map_one,←ha,hz,WithTop.coe_zero,min_self] at ht
      rw [←hb] at ht
      exact_mod_cast ht
    rcases eq_or_lt_of_le hbl with hzb | hbp
    · have hcl : 0≤c := by
        have ht := v.map_le_add (x:=1-l) (y:=l^2)
          (show (0:WithTop ℚ)≤v (1-l) by rw [←hb,←hzb];simp)
          (show (0:WithTop ℚ)≤v (l^2) by simp [←ha,hz])
        change (0:WithTop ℚ)≤v (branchQuadratic l) at ht
        rw [←hc] at ht
        exact_mod_cast ht
      exfalso;linarith
    · have hv := positive_cusp_values v hb.symm hbp
      rw [branch_quadratic_one_sub] at hv
      have hcz : c=0 := by exact_mod_cast hc.trans hv.2
      have hb4 : b=4 := by linarith
      right;left
      simpa [←ha,←hb,hz,hb4]
  · have hv := positive_cusp_values v ha.symm hpos
    have hbz : b=0 := by exact_mod_cast hb.trans hv.1
    have hcz : c=0 := by exact_mod_cast hc.trans hv.2
    have ha4 : a=4 := by linarith
    left
    simpa [←ha,←hb,ha4,hbz]
end ArithCoh.Parshin.IterationThirtyEight
