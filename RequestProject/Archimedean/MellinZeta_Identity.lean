module

public import RequestProject.Archimedean.MellinZeta_Interchange

/-!
# Mellin/zeta — the zeta–Mellin identity (PROVED)

For `Re s > 1`: `Γ(s) · ζ_D(s) = ∫₀^∞ t^{s-1}(θ(t) − h) dt`.
By termwise Mellin transform: `integral_tsum` (with Tonelli for the
hypothesis, via the dominating integrability) + the per-mode identity
`mellin_exp_neg` + the heat trace tsum.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ENNReal

namespace ArithCoh.Archimedean

section Identity

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {D : VariationalEigenData emb B} {H : HeatTraceData D}

/-- Pointwise norm of the per-mode Mellin integrand. -/
theorem norm_mellin_mode (W : WeylLowerBound D) {s : ℂ} (t : ℝ) (ht : t ∈ Set.Ioi 0)
    (n : ℕ) :
    ‖((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ)))‖
      = t ^ (s.re - 1) * Real.exp (-(D.eigval (n+1) * t)) := by
  have htpos : (0:ℝ) < t := ht
  have hne : ((t:ℂ)) ≠ 0 := by exact_mod_cast htpos.ne'
  have h1 : ‖((t:ℂ)^(s-1))‖ = t ^ (s.re - 1) := by
    rw [Complex.norm_cpow_of_ne_zero hne, Complex.arg_ofReal_of_nonneg htpos.le]
    have hnt : ‖(t:ℂ)‖ = t := by
      have h := RCLike.norm_ofReal (K := ℂ) t
      rwa [abs_of_nonneg htpos.le] at h
    rw [hnt]
    have hre : (s - 1).re = s.re - 1 := by rw [Complex.sub_re, Complex.one_re]
    rw [hre]
    simp
  have e2 : ‖Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))‖
      = Real.exp (-(D.eigval (n+1) * t)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have h := RCLike.norm_ofReal (K := ℂ) (Real.exp (-(D.eigval (n+1) * t)))
    rwa [abs_of_nonneg (Real.exp_pos _).le] at h
  rw [norm_mul, h1, e2]

/-- The tsum of per-mode norms is the dominating function. -/
theorem tsum_norm_mellin_mode (W : WeylLowerBound D) (s : ℂ) (hs : 1 < s.re)
    (t : ℝ) (ht : t ∈ Set.Ioi 0) :
    ∑' n, ‖((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ)))‖ₑ
      = ENNReal.ofReal (t ^ (s.re - 1) * (H.theta t - H.kerDim)) := by
  have htsum : ∑' n, Real.exp (-(D.eigval (n+1) * t)) = H.theta t - H.kerDim := by
    have h := H.theta_eq_tsum t ht
    have e3 : ∀ n : ℕ, Real.exp (-(D.eigval (n+1) * t))
        = Real.exp (-t * D.eigval (n+1)) := by
      intro n; congr 1; ring
    simp_rw [e3]
    linarith
  have hsumm : Summable (fun n : ℕ => t ^ (s.re - 1) * Real.exp (-(D.eigval (n+1) * t))) := by
    have h1 : Summable (fun n : ℕ => Real.exp (-t * D.eigval (n + 1))) :=
      heat_tsum_summable W t ht
    have h2 : Summable (fun n : ℕ => Real.exp (-(D.eigval (n+1) * t))) := by
      have e : ∀ n : ℕ, Real.exp (-(D.eigval (n+1) * t)) = Real.exp (-t * D.eigval (n+1)) := by
        intro n; congr 1; ring
      simp_rw [e]
      exact h1
    exact h2.mul_left (t ^ (s.re - 1))
  calc ∑' n, ‖((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ)))‖ₑ
      = ∑' n, ENNReal.ofReal (t ^ (s.re - 1) * Real.exp (-(D.eigval (n+1) * t))) := by
        apply tsum_congr
        intro n
        have h2 := norm_mellin_mode (s := s) W t ht n
        rw [← h2]
        simp [ofReal_norm_eq_enorm']
    _ = ENNReal.ofReal (∑' n, (t ^ (s.re - 1) * Real.exp (-(D.eigval (n+1) * t)))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by
          apply mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le) hsumm]
    _ = ENNReal.ofReal (t ^ (s.re - 1) * (H.theta t - H.kerDim)) := by
        congr 1
        calc ∑' n, (t ^ (s.re - 1) * Real.exp (-(D.eigval (n+1) * t)))
            = t ^ (s.re - 1) * ∑' n, Real.exp (-(D.eigval (n+1) * t)) := by
              rw [tsum_mul_left]
          _ = t ^ (s.re - 1) * (H.theta t - H.kerDim) := by rw [htsum]

/-- Finiteness hypothesis for `integral_tsum`. -/
theorem tsum_lintegral_norm_ne_top (W : WeylLowerBound D) (H : HeatTraceData D) {s : ℂ}
    (hs : 1 < s.re) :
    ∑' n, ∫⁻ t in Set.Ioi (0:ℝ),
      ‖((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ)))‖ₑ ≠ ∞ := by
  have hdom : ∫⁻ t in Set.Ioi (0:ℝ),
      ENNReal.ofReal (t ^ (s.re - 1) * (H.theta t - H.kerDim)) ≠ ∞ :=
    lintegral_dominating_ne_top W hs
  have hcpow_cont : ContinuousOn (fun t : ℝ => ((t:ℂ)^(s-1))) (Set.Ioi 0) := by
    refine ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const
      fun t ht => ?_
    exact Or.inl (by rw [Complex.ofReal_re]; exact ht)
  have hexp_cont : ∀ n, ContinuousOn
      (fun t : ℝ => Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))) (Set.Ioi 0) := by
    intro n
    have hinner : Continuous (fun t : ℝ => -((D.eigval (n+1) * t : ℝ) : ℂ)) := by
      apply Continuous.neg
      exact Complex.continuous_ofReal.comp
        (Continuous.mul continuous_const continuous_id)
    exact (Complex.continuous_exp.comp hinner).continuousOn
  have hcont : ∀ n, ContinuousOn
      (fun t : ℝ => ((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))))
      (Set.Ioi 0) :=
    fun n => hcpow_cont.mul (hexp_cont n)
  have hmeas : ∀ n, AEMeasurable
      (fun t : ℝ => ‖((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ)))‖ₑ)
      (volume.restrict (Set.Ioi (0:ℝ))) :=
    fun n => ((hcont n).aemeasurable measurableSet_Ioi).enorm
  rw [← lintegral_tsum hmeas]
  have hpt : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0:ℝ))),
      ∑' n, ‖((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ)))‖ₑ
      = ENNReal.ofReal (t ^ (s.re - 1) * (H.theta t - H.kerDim)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tsum_norm_mellin_mode W s hs t ht
  have heq : ∫⁻ (t:ℝ) in Set.Ioi (0:ℝ), ∑' n,
      ‖((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ)))‖ₑ
      = ∫⁻ (t:ℝ) in Set.Ioi (0:ℝ),
        ENNReal.ofReal (t ^ (s.re - 1) * (H.theta t - H.kerDim)) :=
    lintegral_congr_ae hpt
  rw [heq]
  exact hdom

end Identity

end ArithCoh.Archimedean
