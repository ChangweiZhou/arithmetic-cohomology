module

public import RequestProject.Theta.SpinRefine.LoopSubdivide
public import RequestProject.Theta.SpinRefine.FormRestrict

/-!
# Subdivision does not change periods

`chainIntegral_subLoop`: the period of the restricted form `R.formsEquiv f` along the subdivided
loop of `R.atlas` is the period of `f` along `γ`. Piece `m` of segment `k` contributes
`∫_{m/N}^{(m+1)/N} γ_k'(x) f(γ_k(x)) dx` (affine change of variables, `N = n + 1`), and these
integrals add up to the integral over `[0, 1]`.
-/

@[expose] public noncomputable section

open Set Metric Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta.SpinRefine.Subdivide

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} {R : DiscRefinement S} {n : ℕ}
  {len : ℕ} {C : ChartChain S len} (hA : R.AdaptedChain C n) (f : holForms S)

/-- The integrand of the period of `f` along segment `k`. -/
def segIntegrand (C : ChartChain S len) (f : holForms S) (k : Fin (len + 1)) (x : ℝ) : ℂ :=
  deriv (C.curve k) x * f.1 (C.index k) (C.curve k x)

theorem piece_mem' (k : Fin (len + 1)) (m : Fin (n + 1)) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    piece C n k m t ∈ (R.atlas.chart (disc hA k m)).target := by
  rw [show (R.atlas.chart (disc hA k m)).target =
    ball (R.center (disc hA k m)) (R.radius (disc hA k m)) from R.chart_target _]
  exact maps_disc hA _ _ (aff_mem_Icc (uIcc_unit.mp ht))

theorem piece_period (k : Fin (len + 1)) (m : Fin (n + 1)) :
    period (holFormToDifferential R.atlas (R.formsEquiv f)) (disc hA k m) (piece C n k m) =
      ∫ x in (((m : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))..((((m : ℕ) + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)),
        segIntegrand C f k x := by
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : N ≠ 0 := N_pos.ne'
  unfold period
  rw [intervalIntegral.integral_congr (g := fun t => (1 / N) • segIntegrand C f k
    ((1 / N) * t + (m : ℝ) / N)) fun t ht => ?_]
  · rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_add _ (by simpa using hN),
      smul_smul]
    simp only [mul_zero, zero_add, mul_one]
    rw [show (1 / N) * (1 / N)⁻¹ = 1 by field_simp, one_smul]
    congr 1; push_cast; field_simp; ring
  · have haff : aff n m t = (1 / N) * t + (m : ℝ) / N := by unfold aff; field_simp; ring
    simp only
    rw [deriv_piece, coefficient_holFormToDifferential, R.formsEquiv_apply f (piece_mem' hA k m ht),
      parent_disc, ← haff]
    unfold segIntegrand piece
    rw [smul_eq_mul, mul_assoc, Complex.real_smul]

theorem segIntegrand_continuousOn (k : Fin (len + 1)) :
    ContinuousOn (segIntegrand C f k) (Icc (0 : ℝ) 1) :=
  ((C.smooth k).continuous_deriv le_rfl).continuousOn.mul
    ((f.2.1 (C.index k)).continuousOn.comp (C.smooth k).continuous.continuousOn
      fun _ ht => C.mem k (uIcc_unit.mpr ht))

theorem sum_piece_period (k : Fin (len + 1)) :
    ∑ m ∈ Finset.range (n + 1),
        ∫ x in ((m : ℝ) / ((n + 1 : ℕ) : ℝ))..(((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)),
          segIntegrand C f k x =
      ∫ x in (0 : ℝ)..1, segIntegrand C f k x := by
  have hle : ∀ m : ℕ, (m : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
    fun m => div_le_div_of_nonneg_right (by push_cast; linarith) N_pos.le
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := segIntegrand C f k)
    (μ := MeasureTheory.volume) (a := fun m : ℕ => (m : ℝ) / ((n + 1 : ℕ) : ℝ)) (n := n + 1)
    fun m hm => ((segIntegrand_continuousOn f k).mono (by
      rw [uIcc_of_le (hle m)]
      exact Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) N_pos.le)
        ((div_le_one N_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hm)))).intervalIntegrable
  simp only at h
  rw [h, Nat.cast_zero, zero_div, div_self N_pos.ne']

end ArithCoh.Theta.SpinRefine.DiscRefinement

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} {R : DiscRefinement S} {n : ℕ}
  (γ : EmbeddedLoop S) (hA : R.AdaptedChain γ.chain n) (f : holForms S)

/-- **Subdivision does not change periods.** -/
theorem chainIntegral_subLoop :
    chainIntegral R.atlas (subLoop γ hA).toChartLoop (R.formsEquiv f) =
      chainIntegral S γ.toChartLoop f := by
  rw [chainIntegral_apply, chainIntegral_apply]
  change ∑ j, period _ ((subChain hA).index j) ((subChain hA).curve j) =
    ∑ k, period _ (γ.chain.index k) (γ.chain.curve k)
  simp only [subChain_index, subChain_curve, piece_period]
  rw [sum_pieces (fun k (m : ℕ) => ∫ x in ((m : ℝ) / ((n + 1 : ℕ) : ℝ))..
    (((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)), segIntegrand γ.chain f k x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_piece_period]
  rfl

end ArithCoh.Theta.SpinRefine.DiscRefinement
