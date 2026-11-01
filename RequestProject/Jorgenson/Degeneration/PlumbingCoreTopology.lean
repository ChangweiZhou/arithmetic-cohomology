module

public import RequestProject.Jorgenson.Degeneration.PlumbingCoreCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The core as a simple regular closed curve

Equality of points in the annular core has exactly the period-one integer
ambiguity. The same core in the actual plumbing fiber is injective on a
half-open period interval, since the neck inclusion is an open embedding.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Degeneration.Cylinder

theorem corePoint_eq_iff (τ : Parameter) (s t : ℝ) :
    corePoint τ s = corePoint τ t ↔ ∃ n : ℤ, s = t + n := by
  have hrad : (τ.coreRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.coreRadius_pos.ne'
  rw [corePoint, corePoint, mul_right_inj' hrad,
    angularMode, angularMode, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hi := congrArg Complex.im hn
    simp only [frequency, Int.cast_one, add_zero, mul_one, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_zero,
      zero_mul, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im] at hi
    norm_num [Complex.mul_re] at hi
    nlinarith [Real.pi_pos]
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    simp only [frequency, Int.cast_one, add_zero, mul_one]
    push_cast
    ring

theorem corePoint_injOn (τ : Parameter) : Set.InjOn (corePoint τ) (Ico 0 1) := by
  intro s hs t ht h
  obtain ⟨n, hn⟩ := (corePoint_eq_iff τ s t).mp h
  have hlow : (-1 : ℝ) < (n : ℝ) := by linarith [hs.1, ht.2]
  have hhigh : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
  have hnlow : (-1 : ℤ) < n := by exact_mod_cast hlow
  have hnhigh : n < (1 : ℤ) := by exact_mod_cast hhigh
  have hn0 : n = 0 := by omega
  simpa only [hn0, Int.cast_zero, add_zero] using hn

theorem corePoint_regular (τ : Parameter) (t : ℝ) : deriv (corePoint τ) t ≠ 0 := by
  apply norm_pos_iff.mp
  rw [corePoint_deriv_norm]
  exact mul_pos τ.coreRadius_pos (mul_pos (by norm_num) Real.pi_pos)

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem coreCurve_eq_iff (B : BaseCharts X) (τ : Parameter) (s t : ℝ) :
    coreCurve B τ s = coreCurve B τ t ↔ ∃ n : ℤ, s = t + n := by
  constructor
  · intro h
    apply (corePoint_eq_iff τ s t).mp
    exact congrArg Subtype.val ((neck_openEmbedding B τ).injective h)
  · intro h
    apply congrArg (neckInclusion B τ)
    exact Subtype.ext ((corePoint_eq_iff τ s t).mpr h)

theorem coreCurve_injOn (B : BaseCharts X) (τ : Parameter) :
    Set.InjOn (coreCurve B τ) (Ico 0 1) := by
  intro s hs t ht h
  apply corePoint_injOn τ hs ht
  exact congrArg Subtype.val ((neck_openEmbedding B τ).injective h)

end ArithCoh.Jorgenson.Degeneration.Plumbing
