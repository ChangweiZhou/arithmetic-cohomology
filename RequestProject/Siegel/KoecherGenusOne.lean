import Mathlib

/-! # Genus one: modulus-invariant holomorphic functions bounded at the cusps are constant

`koecher_genusOne_const`: if `h` is holomorphic on `ℍ`, `‖h‖` is `Γ(M)`-invariant, and for
every `σ ∈ SL(2, ℤ)` the function `h ∘ σ` is periodic and bounded at `i∞`, then `h` is
constant. No multiplier condition is needed beyond `‖h ∘ γ‖ = ‖h‖` (this is what N06's
modulus-invariant form requires). Proof: cusp functions on the unit disc, the reduction
`ModularGroup.exists_one_half_le_im_smul`, finitely many coset representatives, and the
maximum modulus principle.
-/

open UpperHalfPlane Complex Function Filter
open scoped MatrixGroups Topology Real

noncomputable section
namespace ArithCoh.Siegel

/-- Extension by zero off the upper half-plane. -/
def koecherExt (φ : ℂ → ℂ) (z : ℂ) : ℂ := if 0 < z.im then φ z else 0

theorem koecherExt_periodic {φ : ℂ → ℂ} {w : ℝ}
    (hper : ∀ z : ℂ, 0 < z.im → φ (z + w) = φ z) : Periodic (koecherExt φ) w := by
  intro z
  unfold koecherExt
  simp only [add_im, ofReal_im, add_zero]
  split_ifs with h
  · exact hper z h
  · rfl

theorem koecherExt_eventuallyEq {φ : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im) :
    koecherExt φ =ᶠ[𝓝 z] φ := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with x hx
  simp [koecherExt, show 0 < x.im from hx]

/-- The cusp function of a periodic holomorphic function bounded at `i∞` is holomorphic on
the unit disc and recovers the function. -/
theorem koecher_cusp_data {φ : ℂ → ℂ} {w : ℝ} (hw : 0 < w)
    (hd : DifferentiableOn ℂ φ {z | 0 < z.im})
    (hper : ∀ z : ℂ, 0 < z.im → φ (z + w) = φ z)
    (hbd : ∃ A B : ℝ, ∀ z : ℂ, A ≤ z.im → ‖φ z‖ ≤ B) :
    DifferentiableOn ℂ (Periodic.cuspFunction w (koecherExt φ)) (Metric.ball 0 1) ∧
    ∀ z : ℂ, 0 < z.im → Periodic.cuspFunction w (koecherExt φ) (Periodic.qParam w z) = φ z := by
  have hP := koecherExt_periodic hper
  have hdiff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (koecherExt φ) z := fun z hz =>
    ((hd z hz).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).congr_of_eventuallyEq
      (koecherExt_eventuallyEq hz)
  refine ⟨fun q hq => ?_, fun z hz => ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hq
    rcases eq_or_ne q 0 with rfl | hq0
    · refine (Periodic.differentiableAt_cuspFunction_zero hw hP ?_ ?_).differentiableWithinAt
      · filter_upwards [Filter.preimage_mem_comap (Ioi_mem_atTop (0:ℝ))] with z hz
        exact hdiff z hz
      · obtain ⟨A, B, hAB⟩ := hbd
        refine Asymptotics.IsBigO.of_bound B ?_
        filter_upwards [Filter.preimage_mem_comap (Ici_mem_atTop (max A 1))] with z hz
        have hz' : max A 1 ≤ z.im := hz
        have h0 : 0 < z.im := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz')
        simp only [koecherExt, h0, if_true, Pi.one_apply, norm_one, mul_one]
        exact hAB z ((le_max_left _ _).trans hz')
    · have him := Periodic.im_invQParam_pos_of_norm_lt_one hw hq hq0
      have := Periodic.differentiableAt_cuspFunction hw.ne' hP (hdiff _ him)
      rw [Periodic.qParam_right_inv hw.ne' hq0] at this
      exact this.differentiableWithinAt
  · rw [Periodic.eq_cuspFunction hw.ne' hP]
    simp [koecherExt, hz]


theorem koecher_norm_qParam_le {w : ℝ} (hw : 0 < w) {ξ : ℂ} (hξ : 1 / 2 ≤ ξ.im) :
    ‖Periodic.qParam w ξ‖ ≤ Real.exp (-π / w) := by
  rw [Periodic.norm_qParam, Real.exp_le_exp]
  rw [div_le_div_iff_of_pos_right hw]
  nlinarith [Real.pi_pos]

theorem koecher_exp_lt_one {w : ℝ} (hw : 0 < w) : Real.exp (-π / w) < 1 := by
  rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm, Real.exp_lt_exp]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hw

/-- **Genus-one constancy, modulus-invariant form.** `H σ` plays the role of `h ∘ σ`. If
each `H σ` is holomorphic, periodic and bounded at `i∞`, and `‖h‖` is `Γ(M)`-invariant,
then `h` is constant. (Max modulus on finitely many cusp discs, with the reduction
`exists_one_half_le_im_smul`.) -/
theorem koecher_genusOne_const (M : ℕ) [NeZero M] (H : SL(2, ℤ) → ℂ → ℂ)
    (hcomp : ∀ (σ : SL(2, ℤ)) (τ : ℍ), H σ (τ : ℂ) = H 1 ((σ • τ : ℍ) : ℂ))
    (hd : ∀ σ, DifferentiableOn ℂ (H σ) {z | 0 < z.im})
    (hper : ∀ σ, ∃ w : ℝ, 0 < w ∧ ∀ z : ℂ, 0 < z.im → H σ (z + w) = H σ z)
    (hbd : ∀ σ, ∃ A B : ℝ, ∀ z : ℂ, A ≤ z.im → ‖H σ z‖ ≤ B)
    (hmod : ∀ γ ∈ CongruenceSubgroup.Gamma M, ∀ τ : ℍ,
      ‖H 1 ((γ • τ : ℍ) : ℂ)‖ = ‖H 1 (τ : ℂ)‖) :
    ∃ c : ℂ, ∀ z : ℂ, 0 < z.im → H 1 z = c := by
  choose w hw hperw using hper
  set F : SL(2, ℤ) → ℂ → ℂ := fun σ => Periodic.cuspFunction (w σ) (koecherExt (H σ))
  have hF : ∀ σ, DifferentiableOn ℂ (F σ) (Metric.ball 0 1) ∧
      ∀ z : ℂ, 0 < z.im → F σ (Periodic.qParam (w σ) z) = H σ z :=
    fun σ => koecher_cusp_data (hw σ) (hd σ) (hperw σ) (hbd σ)
  set r : SL(2, ℤ) → ℝ := fun σ => Real.exp (-π / w σ)
  have hr1 : ∀ σ, r σ < 1 := fun σ => koecher_exp_lt_one (hw σ)
  have hsub : ∀ σ, Metric.closedBall (0:ℂ) (r σ) ⊆ Metric.ball 0 1 :=
    fun σ => Metric.closedBall_subset_ball (hr1 σ)
  have hmax : ∀ σ, ∃ q ∈ Metric.closedBall (0:ℂ) (r σ),
      IsMaxOn (norm ∘ F σ) (Metric.closedBall (0:ℂ) (r σ)) q := fun σ =>
    (isCompact_closedBall 0 (r σ)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (Real.exp_pos _).le⟩
      (((hF σ).1.mono (hsub σ)).continuousOn.norm)
  choose qm hqm hqmax using hmax
  haveI : (CongruenceSubgroup.Gamma M).Normal := CongruenceSubgroup.Gamma_normal M
  haveI : Finite (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma M) := Subgroup.finite_quotient_of_finiteIndex
  set rep : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma M → SL(2, ℤ) := fun q => q.out
  obtain ⟨q₀, hq₀⟩ := Finite.exists_max (fun q => ‖F (rep q) (qm (rep q))‖)
  set σs := rep q₀
  set B := ‖F σs (qm σs)‖
  -- every value of `‖h‖` is dominated by `B`
  have hdom : ∀ τ : ℍ, ‖H 1 (τ : ℂ)‖ ≤ B := by
    intro τ
    obtain ⟨δ, hδ⟩ := ModularGroup.exists_one_half_le_im_smul τ
    set ξ : ℍ := δ • τ
    set σ' := rep (QuotientGroup.mk δ⁻¹)
    obtain ⟨⟨h, hh⟩, hσ'⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma M) δ⁻¹
    have hσ'' : σ' = δ⁻¹ * h := hσ'
    have hτ : τ = σ' • (h⁻¹ • ξ) := by
      simp only [ξ, hσ'', ← mul_smul]; group; simp
    have hconj : σ' * h⁻¹ * σ'⁻¹ ∈ CongruenceSubgroup.Gamma M :=
      Subgroup.Normal.conj_mem inferInstance _ (inv_mem hh) σ'
    have e1 : ‖H 1 (τ : ℂ)‖ = ‖H σ' (ξ : ℂ)‖ := by
      rw [hcomp σ' ξ, hτ, ← hmod _ hconj (σ' • ξ)]
      congr 3
      simp only [← mul_smul]; group
    rw [e1]
    have hξ' : 1 / 2 ≤ (ξ : ℂ).im := hδ
    rw [← (hF σ').2 _ ξ.im_pos]
    refine (hqmax σ' (Metric.mem_closedBall.mpr ?_)).trans (hq₀ _)
    rw [dist_zero_right]; exact koecher_norm_qParam_le (hw σ') hξ'
  have hmaxs : IsMaxOn (norm ∘ F σs) (Metric.ball 0 1) (qm σs) := by
    intro z hz
    simp only [Set.mem_setOf_eq, Function.comp_apply]
    rw [Metric.mem_ball, dist_zero_right] at hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hqmax σs (Metric.mem_closedBall_self (Real.exp_pos _).le)
    · have him := Periodic.im_invQParam_pos_of_norm_lt_one (hw σs) hz hz0
      have := (hF σs).2 _ him
      rw [Periodic.qParam_right_inv (hw σs).ne' hz0] at this
      rw [this]
      have h2 := hcomp σs ⟨_, him⟩
      rw [h2]; exact hdom _
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0:ℂ) 1).isPreconnected
    Metric.isOpen_ball (hF σs).1 (hsub σs (hqm σs)) hmaxs
  refine ⟨F σs (qm σs), fun z hz => ?_⟩
  set τ : ℍ := ⟨z, hz⟩
  have e : H 1 z = H σs ((σs⁻¹ • τ : ℍ) : ℂ) := by
    rw [hcomp σs, ← mul_smul, mul_inv_cancel, one_smul]
  rw [e, ← (hF σs).2 _ (σs⁻¹ • τ).im_pos]
  apply hconst
  rw [Metric.mem_ball, dist_zero_right, Periodic.norm_qParam]
  rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm, Real.exp_lt_exp]
  have h3 : (0:ℝ) < ((σs⁻¹ • τ : ℍ) : ℂ).im := (σs⁻¹ • τ).im_pos
  have := hw σs
  apply div_neg_of_neg_of_pos _ this
  nlinarith [Real.pi_pos]

end ArithCoh.Siegel
