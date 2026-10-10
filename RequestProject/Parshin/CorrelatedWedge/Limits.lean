import RequestProject.Parshin.CorrelatedWedge.GridGram

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.CorrelatedWedge
open CompactPlucker

lemma sqrt72_fourth : (Real.sqrt 72)^4=5184 := by
  have h : (Real.sqrt 72)^2=72 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (Real.sqrt 72)]
lemma sqrt72_value : Real.sqrt 72=6*Real.sqrt 2 := by
  rw [show (72:ℝ)=6^2*2 by norm_num,Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs]
  norm_num
lemma exact_correlated_constant : Real.sqrt 9/(Real.sqrt 72)^4=1/1728 := by
  rw [sqrt72_fourth]
  norm_num

/-- Finite-dimensional limit theorem with explicit normalized-matrix convergence.
No root labelling or stable-Hodge convergence is built into this interface. -/
theorem correlated_limit {ι : Type*} {F : Filter ι}
    (A : ι→Matrix (Fin 12) (Fin 3) ℂ) (B : ι→Matrix (Fin 12) (Fin 6) ℂ)
    (l : ι→ℂ) (hl : ∀ i, l i ≠ 0) (r q : ℂ)
    (hr : r^2-r+1=0) (hc : star r=1-r) (hq : ‖q‖=1)
    (hA : Tendsto A F (𝓝 (limit1 r q))) (hB : Tendsto B F (𝓝 (limit2 r q))) :
    Tendsto (fun i => correlatedCost (A i*canonicalScale (l i))
      (B i*quadraticScale (l i))) F (𝓝 (1/1728)) := by
  have ha : Tendsto (fun i => packetNorm (A i)) F (𝓝 (Real.sqrt 72)) := by
    have h := continuous_packet_norm.continuousAt.tendsto.comp hA
    simpa [packetNorm,limit1_mass r q hr hc hq] using h
  have hb : Tendsto (fun i => packetNorm (B i)) F (𝓝 (Real.sqrt 9)) := by
    have h := continuous_packet_norm.continuousAt.tendsto.comp hB
    simpa [packetNorm,limit2_mass r q hr hc hq] using h
  have hp : Real.sqrt 72 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h := hb.div (ha.pow 4) (pow_ne_zero _ hp)
  have hs (i : ι) : correlatedCost (A i*canonicalScale (l i))
      (B i*quadraticScale (l i))=correlatedCost (A i) (B i) :=
    correlated_scale_cancel (A i) (B i) (l i) (hl i)
  simp_rw [hs]
  simpa only [correlatedCost,exact_correlated_constant] using h

/-- Leading coefficients are produced after the exact column rescaling.
The parameter-to-root and FS-row convergence still have to be instantiated. -/
theorem leading_coefficients {ι : Type*} {F : Filter ι}
    (A : ι→Matrix (Fin 12) (Fin 3) ℂ) (B : ι→Matrix (Fin 12) (Fin 6) ℂ)
    (l : ι→ℂ) (hl : ∀ i, l i ≠ 0) (r q : ℂ)
    (hr : r^2-r+1=0) (hc : star r=1-r) (hq : ‖q‖=1)
    (hA : Tendsto A F (𝓝 (limit1 r q))) (hB : Tendsto B F (𝓝 (limit2 r q))) :
    Tendsto (fun i => packetNorm (A i*canonicalScale (l i))/‖l i‖)
      F (𝓝 (6*Real.sqrt 2)) ∧
    Tendsto (fun i => packetNorm (B i*quadraticScale (l i))/‖l i‖^4) F (𝓝 3) := by
  have h1 (i : ι) : packetNorm (A i*canonicalScale (l i))/‖l i‖=packetNorm (A i) := by
    rw [packet_norm_mul,canonical_scale_det]
    exact mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (hl i))
  have h2 (i : ι) : packetNorm (B i*quadraticScale (l i))/‖l i‖^4=packetNorm (B i) := by
    rw [packet_norm_mul,quadratic_scale_det,norm_pow]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (hl i)))
  simp_rw [h1,h2]
  constructor
  · simpa only [packetNorm,limit1_mass r q hr hc hq,sqrt72_value] using
      (continuous_packet_norm.continuousAt.tendsto.comp hA)
  · have h := continuous_packet_norm.continuousAt.tendsto.comp hB
    simpa only [packetNorm,limit2_mass r q hr hc hq,
      show Real.sqrt 9=3 by norm_num] using h

/-- Individual packets vanish, while their ratio has the nonzero limit above. -/
theorem individual_collapse {ι : Type*} {F : Filter ι}
    (A : ι→Matrix (Fin 12) (Fin 3) ℂ) (B : ι→Matrix (Fin 12) (Fin 6) ℂ)
    (l : ι→ℂ) (r q : ℂ) (hA : Tendsto A F (𝓝 (limit1 r q)))
    (hB : Tendsto B F (𝓝 (limit2 r q))) (hl : Tendsto l F (𝓝 0)) :
    Tendsto (fun i => packetNorm (A i*canonicalScale (l i))) F (𝓝 0) ∧
    Tendsto (fun i => packetNorm (B i*quadraticScale (l i))) F (𝓝 0) := by
  have ha := continuous_packet_norm.continuousAt.tendsto.comp hA
  have hb := continuous_packet_norm.continuousAt.tendsto.comp hB
  constructor
  · have h := hl.norm.mul ha
    simpa only [packet_norm_mul,canonical_scale_det,norm_zero,zero_mul] using h
  · have h := (hl.norm.pow 4).mul hb
    simpa [packet_norm_mul,quadratic_scale_det,norm_pow] using h

/-- No final estimate is assumed: convergence to the computed positive constant
produces a one-sided lower bound and a finite upper bound for the correlated norm. -/
theorem correlated_eventual_bounds {ι : Type*} {F : Filter ι}
    (c : ι→ℝ) (h : Tendsto c F (𝓝 (1/1728:ℝ))) :
    ∀ᶠ i in F, (1/3456:ℝ)≤c i ∧ c i≤1/864 := by
  have he := h.eventually (Ioo_mem_nhds (by norm_num : (1/3456:ℝ)<1/1728)
    (by norm_num : (1/1728:ℝ)<1/864))
  exact he.mono fun _ hi => ⟨hi.1.le,hi.2.le⟩

/-- Positive source-Gram determinants with actual limits preserve a nonzero
correlated limit. This does not construct the Hodge/Quillen metrics. -/
theorem hermitian_adapter {ι : Type*} {F : Filter ι} (c g1 g2 : ι→ℝ)
    (d1 d2 : ℝ) (hd1 : 0<d1) (hd2 : 0<d2)
    (hc : Tendsto c F (𝓝 (1/1728:ℝ)))
    (h1 : Tendsto g1 F (𝓝 d1)) (h2 : Tendsto g2 F (𝓝 d2)) :
    Tendsto (fun i => c i*(g1 i)^2/Real.sqrt (g2 i)) F
      (𝓝 ((1/1728:ℝ)*d1^2/Real.sqrt d2)) ∧
      0<(1/1728:ℝ)*d1^2/Real.sqrt d2 := by
  refine ⟨(hc.mul (h1.pow 2)).div (Real.continuous_sqrt.continuousAt.tendsto.comp h2)
    (Real.sqrt_pos.mpr hd2).ne',?_⟩
  positivity
end ArithCoh.Parshin.CorrelatedWedge
