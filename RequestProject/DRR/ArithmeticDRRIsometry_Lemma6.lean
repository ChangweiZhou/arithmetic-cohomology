module

public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma1
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma2
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma3
public import RequestProject.Archimedean.QuillenHeatZeta

/-!
# DRR isometry — Lemma 6: feeder weakening, HEAT-ZETA model norm + Wentworth constants (conditional)

The HEAT-ZETA stream has constructed a *modeled-line* norm
(`quillenMetrizedLine`) with a freely supplied `logT`, not an
identified geometric cohomological determinant Quillen metric.
The log-ratio identity is valid for that model. Wentworth's constants
are tracked in `WentworthConstants` with their stated sum relation.
No universal `a(g)` equality is assumed for the fibre-dependent
Quillen/L² anomaly. It belongs, if proved geometrically, to the
composite Deligne comparison from Lemma 2.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry

/-- The modeled-line anomaly is `−logT` by the explicit metric
definition, not by a Bott–Chern comparison on geometric determinants.
The input `logT` remains a free real parameter here. -/
theorem quillen_anomaly_eq (l2 : M5MetrizedLine) (logT : ℝ) :
    m5NormDefect (quillenMetrizedLine l2 logT) l2 1 = -logT := by
  have heq : l2.genNorm / (quillenMetrizedLine l2 logT).genNorm
      = Real.exp logT := by
    rw [quillenMetrizedLine_genNorm]
    have hne : l2.genNorm ≠ 0 := ne_of_gt l2.genNorm_pos
    have hexp : Real.exp (-logT) ≠ 0 := Real.exp_ne_zero _
    rw [div_eq_iff (mul_ne_zero hne hexp)]
    have hT : Real.exp logT * Real.exp (-logT) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc l2.genNorm = 1 * l2.genNorm := by ring
      _ = (Real.exp logT * Real.exp (-logT)) * l2.genNorm := by rw [hT]
      _ = Real.exp logT * (l2.genNorm * Real.exp (-logT)) := by ring
  unfold m5NormDefect
  simp only [norm_one, one_mul]
  rw [heq, Real.log_exp]

/-- Wentworth's constants land in the pinned normalization framework.
    `ag_factor` is proved from the definitions (rfl). -/
def NormalizationConstants.ofWentworth (C : WentworthConstants) :
    NormalizationConstants C.g where
  a_g := C.wc_ag
  a0 := C.wc_a0
  ag_factor := rfl
  c_g := C.wc_cg
  shift_2pi := 4 * Real.log (2 * Real.pi)
  shift_2pi_eq := rfl

/-- The unconditional *modeled-line* norm-defect cocycle.
The fibre-dependent anomaly equals `-logT` by definition of the
supplied model-line norm. This does **not** identify `-logT` with
Deligne's universal constant `a(g)`, nor construct a Quillen metric
on the actual cohomological determinant line. -/
theorem arithmeticDRR_isometry_quillen {g : ℕ}
    (NC : NormalizationConstants g)
    (l2 : M5MetrizedLine) (logT : ℝ)
    (rhsArakelov rhsFaltings : M5MetrizedLine)
    (faltingsCorrection : ℝ)
    (hFC : m5NormDefect rhsArakelov rhsFaltings 1 = faltingsCorrection)
    (hFCcg : faltingsCorrection = NC.c_g + NC.shift_2pi)
    (mu : ℂ) (hmu : mu ≠ 0) :
    m5NormDefect (quillenMetrizedLine l2 logT) rhsFaltings mu
      = (-logT) + m5DeltaF l2 rhsArakelov mu + faltingsCorrection := by
  let I : MetrizedDRRInput g :=
    { NC := NC
      lamQuillen := quillenMetrizedLine l2 logT
      lamL2 := l2
      anomaly := -logT
      anomaly_eq := quillen_anomaly_eq l2 logT
      rhsArakelov := rhsArakelov
      rhsFaltings := rhsFaltings
      faltingsCorrection := faltingsCorrection
      faltingsCorrection_eq := hFC
      faltingsCorrection_cg := hFCcg
      mu := mu
      mu_ne := hmu }
  exact arithmeticDRR_isometry I

/-- With Wentworth's constants, the a_g + c_g pair collapses via the proved
    sum relation a(g) + c_g + 4(g+1)·log(2π) = 0. -/
theorem totalDefect_wentworth_sum (C : WentworthConstants)
    (I : MetrizedDRRInput C.g)
    (hNC : I.NC.a_g = C.wc_ag ∧ I.NC.c_g = C.wc_cg) :
    I.NC.a_g + I.NC.c_g
      = -(4 * ((C.g : ℝ) + 1) * Real.log (2 * Real.pi)) := by
  rw [hNC.1, hNC.2]
  have h := C.wc_sum_relation
  linarith

end ArithCoh.DRR.Isometry
