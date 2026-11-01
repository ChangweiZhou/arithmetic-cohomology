module

public import RequestProject.Archimedean.MellinZeta_Identity

/-!
# Mellin/zeta — the zeta–Mellin identity, main statement (PROVED)

`Γ(s) · ζ_D(s) = ∫₀^∞ t^{s-1}(θ(t) − h) dt` for `Re s > 1`,
by identifying both sides of `integral_tsum`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ENNReal

namespace ArithCoh.Archimedean

section IdentityMain

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {D : VariationalEigenData emb B} {H : HeatTraceData D}

/-- Per-mode tsum is the Mellin integrand: `∑' f_n = t^{s-1}(θ−h)`. -/
theorem tsum_mellin_mode_eq (W : WeylLowerBound D) {s : ℂ}
    (t : ℝ) (ht : t ∈ Set.Ioi 0) :
    ∑' n, ((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ)))
      = (t:ℂ)^(s-1) * thetaSubH H t := by
  rw [tsum_mul_left]
  congr 1
  have htsum : ∑' n, Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))
      = thetaSubH H t := by
    have hsum : Summable (fun n => Real.exp (-t * D.eigval (n + 1))) :=
      heat_tsum_summable W t ht
    have h := H.theta_eq_tsum t ht
    simp only [thetaSubH]
    have e1 : ∀ n : ℕ, Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))
        = ((Real.exp (-t * D.eigval (n+1)) : ℝ):ℂ) := by
      intro n
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
      congr 1
      congr 1
      ring
    simp_rw [e1, ← Complex.ofReal_tsum _]
    congr 1
    linarith
  exact htsum

/-- The zeta–Mellin identity (PROVED). -/
theorem zeta_mellin_identity (W : WeylLowerBound D) {s : ℂ} (hs : 1 < s.re) :
    Complex.Gamma s * spectralZetaSeries D s = mellinThetaSubH H s := by
  have hfin := tsum_lintegral_norm_ne_top W H hs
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
  have haesm : ∀ n, AEStronglyMeasurable
      (fun t : ℝ => ((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))))
      (volume.restrict (Set.Ioi 0)) :=
    fun n => (hcpow_cont.mul (hexp_cont n)).aestronglyMeasurable measurableSet_Ioi
  have htsum := integral_tsum haesm hfin
  -- LHS of integral_tsum is the Mellin integral
  have hLHS : (∫ t in Set.Ioi (0:ℝ), ∑' n,
      ((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))))
      = mellinThetaSubH H s := by
    have hpt : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0:ℝ))),
        ∑' n, ((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ)))
        = (t:ℂ)^(s-1) * thetaSubH H t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact tsum_mellin_mode_eq W t ht
    have hpt' : ∀ᵐ (t : ℝ) ∂volume, t ∈ Set.Ioi (0:ℝ) →
        ∑' n, ((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ)))
        = (t:ℂ)^(s-1) * thetaSubH H t := by
      rwa [ae_restrict_iff' measurableSet_Ioi] at hpt
    have heq := setIntegral_congr_ae measurableSet_Ioi hpt'
    rw [heq]
    simp only [mellinThetaSubH, mellin, smul_eq_mul]
  -- RHS of integral_tsum is Gamma * zeta
  have hRHS : (∑' n, ∫ t in Set.Ioi (0:ℝ),
      ((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))))
      = Complex.Gamma s * spectralZetaSeries D s := by
    have hper : ∀ n : ℕ, (∫ t in Set.Ioi (0:ℝ),
        ((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))))
        = ((D.eigval (n+1) : ℂ)^(-s)) * Complex.Gamma s := by
      intro n
      have hs0 : 0 < s.re := by linarith [hs]
      have hlam := eigval_pos_of_weyl W n
      have hme := mellin_exp_neg (s := s) (lam := D.eigval (n+1)) hs0 hlam
      -- Bridge: the per-mode integral is `mellin` of the single-exponential
      -- mode (`•` vs `*`, and `↑(-(λt))` vs `-↑(λt)`).
      have h2 : (∫ t in Set.Ioi (0:ℝ),
          ((t:ℂ)^(s-1) * Complex.exp (-((D.eigval (n+1) * t : ℝ) : ℂ))))
          = mellin (fun t : ℝ => Complex.exp (-(D.eigval (n+1) * t))) s := by
        unfold mellin
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        rw [smul_eq_mul, Complex.ofReal_neg]
      rw [h2]
      exact hme
    simp_rw [hper, ← tsum_mul_right, mul_comm (Complex.Gamma s)]
    rfl
  rw [← hRHS, ← htsum, hLHS]

end IdentityMain

end ArithCoh.Archimedean
