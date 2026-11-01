module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0AnalyticForms

/-!
# Periods of `dζ` on the Tate fibre

* `period_tDZ_exp`: along a segment in chart `a`, `exp(2πi ∫ dζ) = u(end)/u(start)` (the
  multiplicative coordinate `tU τ a`; a first-order ODE argument);
* `chainIntegral_tDZ_mem`: the period of `dζ` along **every** closed chart chain is
  `m + n τ′` (`m n : ℤ`): at the joins the multiplicative coordinates differ by powers of `q`;
* `chainIntegral_tDZ_core`: the A-period (core circle) is `1`;
* `chainIntegral_tDZ_bNew`: the B-period of `bNewLoop` is `τ′ + m₀` for some `m₀ : ℤ`.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.FibreMarking

variable (τ : Parameter)

/-! ### One segment -/

/-- **`exp(2πi ∫_γ dζ) = u(γ 1)/u(γ 0)`** for a segment `γ` in chart `a`. -/
theorem period_tDZ_exp (a : tateP1Atlas.ι ⊕ Unit) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) ((tFib τ).chart a).target) :
    Complex.exp (2 * π * Complex.I *
        period (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) a γ) =
      tU τ a (γ 1) / tU τ a (γ 0) := by
  set g : ℝ → ℂ := fun t => deriv γ t * tDZCoeff τ a (γ t)
  set c : ℂ := 2 * π * Complex.I
  have hper : period (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) a γ =
      ∫ t in (0 : ℝ)..1, g t := by
    unfold period
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [ArithCoh.Theta.coefficient_holFormToDifferential, smul_eq_mul, g]
    rw [tDZ_apply τ (hmem ht)]
  set O : Set ℝ := γ ⁻¹' ((tFib τ).chart a).target
  have hO : IsOpen O := ((tFib τ).chart a).open_target.preimage hγ.continuous
  have hIO : Icc (0 : ℝ) 1 ⊆ O := fun t ht => hmem (by rwa [uIcc_of_le zero_le_one])
  have hgc : ContinuousOn g O :=
    (hγ.continuous_deriv le_rfl).continuousOn.mul
      ((tDZCoeff_differentiableOn τ a).continuousOn.comp hγ.continuous.continuousOn
        fun t ht => ht)
  set G : ℝ → ℂ := fun t => ∫ x in (0 : ℝ)..t, g x
  have hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (g t) t := by
    intro t ht
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · refine (hgc.mono ?_).intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (Icc_subset_Icc_right ht.2).trans hIO
    · exact hgc.stronglyMeasurableAtFilter hO t (hIO ht)
    · exact hgc.continuousAt (hO.mem_nhds (hIO ht))
  set F : ℝ → ℂ := fun t => tU τ a (γ t) * Complex.exp (-c * G t)
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    have hz : γ t ∈ ((tFib τ).chart a).target := hIO ht
    have hU : HasDerivAt (fun t => tU τ a (γ t)) (deriv (tU τ a) (γ t) * deriv γ t) t :=
      (tU_hasDerivAt τ a hz).comp t ((hγ.differentiable one_ne_zero t).hasDerivAt)
    have hE : HasDerivAt (fun t => Complex.exp (-c * G t))
        (Complex.exp (-c * G t) * (-c * g t)) t :=
      ((hG t ht).const_mul (-c)).cexp
    have h := hU.mul hE
    convert h using 1
    have hu := tU_ne_zero τ a hz
    have hc : c ≠ 0 := two_pi_I_ne_zero
    simp only [g, tDZCoeff, c]
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (f := F) (a := 0) (b := 1)
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hF t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  simp only [F, hG0, mul_zero, Complex.exp_zero, mul_one] at hconst
  have h0 := tU_ne_zero τ a (hmem (show (0 : ℝ) ∈ uIcc (0 : ℝ) 1 by simp))
  rw [hper]
  change Complex.exp (c * G 1) = _
  rw [eq_div_iff h0, ← hconst, mul_comm, mul_assoc, ← Complex.exp_add]
  simp

/-! ### Closed chains -/

/-- `x` is an integral power of `q`. -/
def IsQPow (x : ℂ) : Prop := ∃ n : ℤ, x = tateQ τ ^ n

theorem isQPow_one : IsQPow τ 1 := ⟨0, by simp⟩

theorem IsQPow.mul {x y : ℂ} (hx : IsQPow τ x) (hy : IsQPow τ y) : IsQPow τ (x * y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m + n, (zpow_add₀ (tateQ_ne_zero τ) m n).symm⟩

theorem isQPow_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsQPow τ (f i)) :
    IsQPow τ (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsQPow τ) (fun _ _ => IsQPow.mul τ) (isQPow_one τ) h

/-- At a common point, the multiplicative coordinates of two charts differ by a power of `q`. -/
theorem isQPow_div_of_join {a b : tateP1Atlas.ι ⊕ Unit} {z w : ℂ}
    (hz : z ∈ ((tFib τ).chart a).target) (hw : w ∈ ((tFib τ).chart b).target)
    (h : ((tFib τ).chart a).symm z = ((tFib τ).chart b).symm w) :
    IsQPow τ (tU τ a z / tU τ b w) := by
  have hu := tU_ne_zero τ a hz
  have hv := tU_ne_zero τ b hw
  have he : tateE τ (tU τ b w) = tateE τ (tU τ a z) := by
    rw [tU_tateE τ a hz, tU_tateE τ b hw, h]
  obtain ⟨n, hn⟩ := tateE_eq_iff hv hu he
  refine ⟨n, ?_⟩
  rw [hn]
  field_simp

/-- **The period of `dζ` along every closed chart chain lies in `ℤ + τ′ℤ`.** -/
theorem chainIntegral_tDZ_mem (γ : ArithCoh.Theta.ChartLoop (tFib τ)) :
    ∃ m n : ℤ, ArithCoh.Theta.chainIntegral _ γ (tDZ τ) = m + n * tatePeriod τ := by
  set C := γ.chain
  set P : Fin (γ.len + 1) → ℂ := fun k => tU τ (C.index k) (C.curve k 0)
  set Q : Fin (γ.len + 1) → ℂ := fun k => tU τ (C.index k) (C.curve k 1)
  have hm0 : ∀ k, C.curve k 0 ∈ ((tFib τ).chart (C.index k)).target := fun k => C.mem k (by simp)
  have hm1 : ∀ k, C.curve k 1 ∈ ((tFib τ).chart (C.index k)).target := fun k => C.mem k (by simp)
  have hexp : Complex.exp (2 * π * Complex.I * ArithCoh.Theta.chainIntegral _ γ (tDZ τ)) =
      ∏ k, Q k / P k := by
    change Complex.exp (2 * π * Complex.I *
      C.integral (ArithCoh.Theta.holFormToDifferential _ (tDZ τ))) = _
    unfold ChartChain.integral
    rw [Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun k _ => period_tDZ_exp τ _ (C.smooth k) (C.mem k)
  have htel : ∏ k, Q k / P k =
      (∏ k : Fin γ.len, Q k.castSucc / P k.succ) * (Q (Fin.last γ.len) / P 0) := by
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Fin.prod_univ_castSucc Q,
      Fin.prod_univ_succ P]
    have hP0 := tU_ne_zero τ _ (hm0 0)
    have hPs : ∏ k : Fin γ.len, P k.succ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => tU_ne_zero τ _ (hm0 k.succ)
    field_simp
  have hq : IsQPow τ (∏ k, Q k / P k) := by
    rw [htel]
    refine (isQPow_prod τ _ _ fun k _ => ?_).mul τ ?_
    · exact isQPow_div_of_join τ (hm1 k.castSucc) (hm0 k.succ) (C.join k)
    · exact isQPow_div_of_join τ (hm1 (Fin.last γ.len)) (hm0 0) γ.closed
  obtain ⟨N, hN⟩ := hq
  rw [← hexp, ← exp_tatePeriod, ← Complex.exp_int_mul] at hN
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hN
  refine ⟨m, N, ?_⟩
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
  apply mul_left_cancel₀ hc
  rw [hm]
  ring

/-! ### The A-period -/

/-- The core circle in the fibre atlas `tFib τ`. -/
abbrev tCore : ArithCoh.Theta.EmbeddedLoop (tFib τ) :=
  coreLoop tateBase τ tateP1Atlas tateP1_hcharts (tateP1_he₁ ▸ tateP1_hcharts tateE1)
    (tateP1_he₂ ▸ tateP1_hcharts tateE2)

/-- **The A-period of `dζ` is `1`.** -/
theorem chainIntegral_tDZ_core :
    ArithCoh.Theta.chainIntegral _ (tCore τ).toChartLoop (tDZ τ) = 1 := by
  change (coreChartChain tateBase τ tateP1Atlas tateP1_hcharts _ _).integral
    (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) = 1
  rw [coreChartChain_integral]
  have hmem : ∀ t, corePoint τ t ∈ ((tFib τ).chart (Sum.inr ())).target := by
    intro t
    change corePoint τ t ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact corePoint_mem τ t
  unfold period
  have hc : ∀ t ∈ uIcc (0 : ℝ) 1, deriv (corePoint τ) t •
      ArithCoh.Jorgenson.Degeneration.Differentials.coefficient
        (ArithCoh.Theta.holFormToDifferential _ (tDZ τ)) (Sum.inr ()) (corePoint τ t) = 1 := by
    intro t _
    rw [ArithCoh.Theta.coefficient_holFormToDifferential, tDZ_apply τ (hmem t), smul_eq_mul,
      corePoint_deriv, tDZCoeff]
    have hd : deriv (tU τ (Sum.inr ())) (corePoint τ t) = 1 := deriv_id _
    rw [hd]
    change corePoint τ t * ((2 * π : ℝ) * Complex.I) * (1 / (2 * π * Complex.I * corePoint τ t)) = 1
    have h0 := corePoint_ne_zero τ t
    have hc : (2 * π * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
    push_cast
    field_simp
  rw [intervalIntegral.integral_congr hc]
  simp

/-! ### The B-period of `bNewLoop` -/

section BNew

variable {s : ℝ} (hs : τ.value = (s : ℂ)) (hs0 : 0 < s) (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)
variable (hb : b0 s r + b1 s r ≤ 3)

include hs hs0 hr hr1 in
/-- **`exp(2πi B) = q`** for the new B-loop. -/
theorem exp_chainIntegral_tDZ_bNew :
    Complex.exp (2 * π * Complex.I *
        ArithCoh.Theta.chainIntegral _ (bNewLoop τ hs hs0 r hr hr1 hb).toChartLoop (tDZ τ)) =
      tateQ τ := by
  have hr0 : 0 < r := by linarith
  set C := bNewChain τ hs hs0 r hr hr1 hb
  change Complex.exp (2 * π * Complex.I *
    C.integral (ArithCoh.Theta.holFormToDifferential _ (tDZ τ))) = _
  unfold ChartChain.integral
  rw [Finset.mul_sum, Complex.exp_sum]
  rw [Finset.prod_congr rfl fun k _ => period_tDZ_exp τ _ (C.smooth k) (C.mem k)]
  rw [Fin.prod_univ_two]
  have hm0 : ∀ k, C.curve k 0 ∈ ((tFib τ).chart (C.index k)).target := fun k => C.mem k (by simp)
  have hm1 : ∀ k, C.curve k 1 ∈ ((tFib τ).chart (C.index k)).target := fun k => C.mem k (by simp)
  have hU0 : ∀ t, C.curve 0 t ∈ ((tFib τ).chart (C.index 0)).target →
      tU τ (C.index 0) (C.curve 0 t) = 2 * radialSeg r t := by
    intro t ht
    rw [bNewChain_index0, bNewChain_curve0] at ht ⊢
    change 2 * (tFib τ).chart (Sum.inl tateNref)
      (((tFib τ).chart (Sum.inl tateNref)).symm (radialSeg r t)) = _
    rw [((tFib τ).chart (Sum.inl tateNref)).right_inv ht]
  have hU1 : ∀ t, tU τ (C.index 1) (C.curve 1 t) = nkCurve τ r s t := by
    intro t
    rw [bNewChain_index1, bNewChain_curve1]
    rfl
  rw [hU0 0 (hm0 0), hU0 1 (hm1 0), hU1 0, hU1 1, radialSeg_one, radialSeg_zero, nkCurve_zero,
    nkCurve_one, neckCrossing_zero τ r hr0, neckCrossing_one τ r hr0, tateQ, hs]
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  push_cast
  field_simp
  ring

include hs hs0 hr hr1 in
/-- **The B-period of `dζ` along the new B-loop is `τ′ + m₀`.** -/
theorem chainIntegral_tDZ_bNew :
    ∃ m₀ : ℤ, ArithCoh.Theta.chainIntegral _ (bNewLoop τ hs hs0 r hr hr1 hb).toChartLoop (tDZ τ) =
      tatePeriod τ + m₀ := by
  have h := exp_chainIntegral_tDZ_bNew τ hs hs0 r hr hr1 hb
  rw [← exp_tatePeriod] at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨m, ?_⟩
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
  apply mul_left_cancel₀ hc
  rw [hm]
  ring

end BNew

end ArithCoh.Jorgenson.Degeneration.PairZero
