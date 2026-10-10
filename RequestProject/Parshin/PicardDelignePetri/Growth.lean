import RequestProject.Parshin.PicardDelignePetri.CompactFamily
import Mathlib.Topology.Algebra.Order.Field

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.PicardDelignePetri

def thicknessDegree (t : ℝ) : ℝ := Real.log (256*t^3-27)/6

theorem thickness_lower_bound {t : ℝ} (ht : 1≤t) :
    Real.log t/2≤thicknessDegree t := by
  have hpos : 0<t := by linarith
  have hpow : (1:ℝ)≤t^3 := one_le_pow₀ ht
  have hdelta : t^3≤256*t^3-27 := by linarith
  have hl := Real.log_le_log (pow_pos hpos 3) hdelta
  rw [Real.log_pow] at hl
  norm_num at hl
  unfold thicknessDegree
  linarith

theorem thickness_tendsto : Tendsto thicknessDegree atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁:=fun t : ℝ => (1/2)*Real.log t)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    convert thickness_lower_bound ht using 1 <;> ring
  · exact Real.tendsto_log_atTop.const_mul_atTop (by norm_num)

/-- Finite defect and a divergent total thickness/delta denominator yield
slope one. The denominator is the full thickness-weighted denominator. -/
theorem ratio_from_defect_limit {ι : Type*} {l : Filter ι} (w T : ι → ℝ) (a : ℝ)
    (hdef : Tendsto (fun i => w i-T i) l (𝓝 a)) (hT : Tendsto T l atTop) :
    Tendsto (fun i => w i/T i) l (𝓝 1) := by
  have hd := hdef.div_atTop hT
  have hh : Tendsto (fun i => 1+(w i-T i)/T i) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add hd
  apply hh.congr'
  filter_upwards [hT.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  field_simp
  ring

end ArithCoh.Parshin.PicardDelignePetri
