module

public import RequestProject.Archimedean.M5NormDefectCore
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Norm defects of actual maps of complex lines

The scalar is computed from an actual linear equivalence and two actual
frames. The M5 defect then agrees with the norm ratio on every nonzero
vector and is independent of both frames. This supplies the carrier and
scalar part of the convention-transport interface. It does not construct
the canonical DRR equivalence or identify its geometric metrics.
-/

@[expose] public noncomputable section
namespace ArithCoh.DRR.ActualLine
open ArithCoh.Archimedean

variable {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
  [NormedAddCommGroup M] [NormedSpace ℂ M]

/-- A genuine complex frame determines its positive generator norm. -/
def metrized (e : ℂ ≃ₗ[ℂ] L) : M5MetrizedLine where
  genNorm := ‖e 1‖
  genNorm_pos := norm_pos_iff.mpr (by
    intro h
    have := e.injective (h.trans (map_zero e).symm)
    exact one_ne_zero this)

/-- The coefficient of the actual map in actual source and target frames. -/
def scalar (f : L ≃ₗ[ℂ] M) (e : ℂ ≃ₗ[ℂ] L) (t : ℂ ≃ₗ[ℂ] M) : ℂ :=
  t.symm (f (e 1))

lemma frame_apply (e : ℂ ≃ₗ[ℂ] L) (c : ℂ) : e c = c • e 1 := by
  simpa using e.map_smul c (1 : ℂ)

lemma scalar_ne_zero (f : L ≃ₗ[ℂ] M) (e : ℂ ≃ₗ[ℂ] L) (t : ℂ ≃ₗ[ℂ] M) :
    scalar f e t ≠ 0 := by
  intro h
  have h1 : f (e 1) = 0 := by
    have := congrArg t h
    simpa [scalar] using this
  have h2 : e 1 = 0 := f.injective (h1.trans (map_zero f).symm)
  exact one_ne_zero (e.injective (h2.trans (map_zero e).symm))

/-- Coefficients respect composition of the actual linear equivalences.
The intermediate frame cancels, supplying the exact scalar identification
needed by norm-defect composition on geometric determinant maps. -/
theorem scalar_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (f : L ≃ₗ[ℂ] M) (g : M ≃ₗ[ℂ] P) (e : ℂ ≃ₗ[ℂ] L)
    (t : ℂ ≃ₗ[ℂ] M) (u : ℂ ≃ₗ[ℂ] P) :
    scalar (f.trans g) e u = scalar g t u * scalar f e t := by
  change u.symm (g (f (e 1))) = u.symm (g (t 1)) * t.symm (f (e 1))
  conv_lhs => rw [← t.apply_symm_apply (f (e 1)), frame_apply]
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]

/-- The formal scalar-norm product is the norm of the image of the actual
source generator. No scalar identification is supplied as a hypothesis. -/
lemma norm_scalar (f : L ≃ₗ[ℂ] M) (e : ℂ ≃ₗ[ℂ] L) (t : ℂ ≃ₗ[ℂ] M) :
    ‖scalar f e t‖ * (metrized t).genNorm = ‖f (e 1)‖ := by
  change ‖scalar f e t‖ * ‖t 1‖ = _
  rw [← norm_smul, ← frame_apply]
  exact congrArg norm (t.apply_symm_apply _)

/-- A complex-linear map between lines has the same norm ratio on every
nonzero vector. The frame supplies dimension one, not a metric identity. -/
lemma norm_ratio (f : L ≃ₗ[ℂ] M) (e : ℂ ≃ₗ[ℂ] L) (x : L) (hx : x ≠ 0) :
    ‖f x‖ / ‖x‖ = ‖f (e 1)‖ / ‖e 1‖ := by
  let c := e.symm x
  have hc : c ≠ 0 := by
    intro h
    apply hx
    have := congrArg e h
    simpa [c] using this
  have hcN : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have heN : ‖e 1‖ ≠ 0 := ne_of_gt (metrized e).genNorm_pos
  have hex : x = c • e 1 := by rw [← frame_apply]; exact (e.apply_symm_apply x).symm
  rw [hex, map_smul, norm_smul, norm_smul]
  field_simp

/-- The M5 defect on the derived scalar is the defect of this same map on
any actual nonzero determinant vector. -/
theorem defect_eq (f : L ≃ₗ[ℂ] M) (e : ℂ ≃ₗ[ℂ] L) (t : ℂ ≃ₗ[ℂ] M)
    (x : L) (hx : x ≠ 0) :
    m5NormDefect (metrized e) (metrized t) (scalar f e t) =
      -Real.log (‖f x‖ / ‖x‖) := by
  unfold m5NormDefect
  rw [norm_scalar, norm_ratio f e x hx]
  rfl

/-- Replacing either actual frame changes its norm and the derived scalar
in compensating ways. This equality concerns the same actual map. -/
theorem defect_frame_independent (f : L ≃ₗ[ℂ] M)
    (e e' : ℂ ≃ₗ[ℂ] L) (t t' : ℂ ≃ₗ[ℂ] M) :
    m5NormDefect (metrized e') (metrized t') (scalar f e' t') =
      m5NormDefect (metrized e) (metrized t) (scalar f e t) := by
  have he : e 1 ≠ 0 := norm_pos_iff.mp (metrized e).genNorm_pos
  rw [defect_eq f e' t' (e 1) he, defect_eq f e t (e 1) he]

/-- An exact defect is equivalent to the actual map scaling the norm of
EVERY vector by the prescribed positive factor. -/
theorem defect_eq_iff (f : L ≃ₗ[ℂ] M) (e : ℂ ≃ₗ[ℂ] L) (t : ℂ ≃ₗ[ℂ] M) (d : ℝ) :
    m5NormDefect (metrized e) (metrized t) (scalar f e t) = d ↔
      ∀ x : L, ‖f x‖ = Real.exp (-d) * ‖x‖ := by
  have he : e 1 ≠ 0 := norm_pos_iff.mp (metrized e).genNorm_pos
  constructor
  · intro hd x
    by_cases hx : x = 0
    · simp [hx]
    have hp : 0 < ‖f x‖ / ‖x‖ := div_pos
      (norm_pos_iff.mpr (fun h => hx (f.injective (h.trans (map_zero f).symm))))
      (norm_pos_iff.mpr hx)
    rw [defect_eq f e t x hx] at hd
    have h := congrArg (fun z : ℝ => Real.exp (-z)) hd
    dsimp only at h
    rw [neg_neg, Real.exp_log hp] at h
    exact (div_eq_iff (norm_ne_zero_iff.mpr hx)).mp h
  · intro h
    rw [defect_eq f e t (e 1) he, h (e 1),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr he), Real.log_exp, neg_neg]

end ArithCoh.DRR.ActualLine
