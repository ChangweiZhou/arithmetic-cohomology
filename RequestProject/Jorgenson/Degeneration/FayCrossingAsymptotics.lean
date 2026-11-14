module

public import RequestProject.Jorgenson.Degeneration.FayCoefficientPrimitives
public import RequestProject.Jorgenson.Degeneration.PlumbingCrossingPeriods

/-! # First-order error in the regular neck-crossing contribution

Both moving endpoint primitives are first order in τ. At the fixed endpoint,
the Neumann sewing error gives the same estimate. Thus the regular contribution
has a fixed finite limit with an explicit first-order error, independently of
the logarithmically growing length of the neck crossing.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Fay

open Plumbing Set Topology Filter

def regularCrossingCorrection (a : CoeffSpace) (τ : ℂ) (r : ℝ) : ℂ :=
  (coefficientPrimitive a 0 (τ / r) - coefficientPrimitive a 0 r) +
    (coefficientPrimitive a 1 r - coefficientPrimitive a 1 (τ / r))

def regularCrossingLimit (a₀ : CoeffSpace) (r : ℝ) : ℂ :=
  -coefficientPrimitive a₀ 0 r + coefficientPrimitive a₀ 1 r

theorem regularCrossing_error (K : KernelColumns) (a₀ : CoeffSpace) (τ : ℂ)
    (ha : K.admissible τ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hτ : ‖τ‖ ≤ r ^ 2) :
    ‖regularCrossingCorrection (K.solvedCoefficients a₀ τ) τ r - regularCrossingLimit a₀ r‖ ≤
      (4 * ‖a₀‖ / ((1 - r) * r) + 16 * K.C * ‖a₀‖ * r / (1 - r)) * ‖τ‖ := by
  let a := K.solvedCoefficients a₀ τ
  have han : ‖a‖ ≤ 2 * ‖a₀‖ := by
    classical
    dsimp only [a]
    rw [KernelColumns.solvedCoefficients, dif_pos ha]
    exact K.solution_norm τ ha a₀
  have hrn : ‖(r : ℂ)‖ = r := by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hb (j : Fin 2) : ‖coefficientPrimitive a j (τ / r)‖ ≤
      ((2 * ‖a₀‖) / (1 - r)) * (‖τ‖ / r) := by
    apply (coefficientPrimitive_small_endpoint a j τ hr hr1 hτ).trans
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (norm_nonneg τ) hr.le)
    exact div_le_div_of_nonneg_right han (by linarith)
  have he (j : Fin 2) : ‖coefficientPrimitive a j r - coefficientPrimitive a₀ j r‖ ≤
      ((8 * K.C * ‖τ‖ * ‖a₀‖) / (1 - r)) * r := by
    have h := sewnPrimitive_error K a₀ τ j hr1 (z := (r : ℂ)) (le_of_eq hrn)
    rwa [hrn] at h
  have hrepr : regularCrossingCorrection a τ r - regularCrossingLimit a₀ r =
      coefficientPrimitive a 0 (τ / r) -
        (coefficientPrimitive a 0 r - coefficientPrimitive a₀ 0 r) +
        (coefficientPrimitive a 1 r - coefficientPrimitive a₀ 1 r) -
        coefficientPrimitive a 1 (τ / r) := by
    unfold regularCrossingCorrection regularCrossingLimit
    ring
  change ‖regularCrossingCorrection a τ r - regularCrossingLimit a₀ r‖ ≤ _
  rw [hrepr]
  have h₁ := norm_sub_le (coefficientPrimitive a 0 (τ / r))
    (coefficientPrimitive a 0 r - coefficientPrimitive a₀ 0 r)
  have h₂ := norm_add_le
    (coefficientPrimitive a 0 (τ / r) - (coefficientPrimitive a 0 r - coefficientPrimitive a₀ 0 r))
    (coefficientPrimitive a 1 r - coefficientPrimitive a₀ 1 r)
  have h₃ := norm_sub_le
    (coefficientPrimitive a 0 (τ / r) - (coefficientPrimitive a 0 r - coefficientPrimitive a₀ 0 r) +
      (coefficientPrimitive a 1 r - coefficientPrimitive a₀ 1 r))
    (coefficientPrimitive a 1 (τ / r))
  have hbound : ‖coefficientPrimitive a 0 (τ / r) -
        (coefficientPrimitive a 0 r - coefficientPrimitive a₀ 0 r) +
        (coefficientPrimitive a 1 r - coefficientPrimitive a₀ 1 r) -
        coefficientPrimitive a 1 (τ / r)‖ ≤
      2 * (((2 * ‖a₀‖) / (1 - r)) * (‖τ‖ / r)) +
        2 * (((8 * K.C * ‖τ‖ * ‖a₀‖) / (1 - r)) * r) := by
    linarith [hb 0, hb 1, he 0, he 1]
  apply hbound.trans_eq
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem regularCrossing_tendsto (K : KernelColumns) (a₀ : CoeffSpace)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {α : Type*} {F : Filter α}
    (τ : α → ℂ) (hτ : Tendsto τ F (𝓝 0)) :
    Tendsto (fun t => regularCrossingCorrection (K.solvedCoefficients a₀ (τ t)) (τ t) r)
      F (𝓝 (regularCrossingLimit a₀ r)) := by
  have hn : Tendsto (fun t => ‖τ t‖) F (𝓝 (0 : ℝ)) := by simpa using hτ.norm
  have hs := hn.eventually_lt_const (sq_pos_of_pos hr)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [hs, K.eventually_admissible τ hτ] with t ht ha
    exact regularCrossing_error K a₀ (τ t) ha hr hr1 ht.le
  · simpa using hn.const_mul
      (4 * ‖a₀‖ / ((1 - r) * r) + 16 * K.C * ‖a₀‖ * r / (1 - r))

def sewnCrossingPeriod (K : KernelColumns) (a₀ : CoeffSpace) (τ : Parameter)
    (r : ℝ) (residue : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, sewnDifferential τ residue
    (coefficientFunction (K.solvedCoefficients a₀ τ.value) 0)
    (coefficientFunction (K.solvedCoefficients a₀ τ.value) 1) (neckCrossing τ r t) *
      deriv (neckCrossing τ r) t

/-- The actual local neck period has the required logarithmic term and
an explicitly identified finite constant. This is the neck contribution;
the complete B-cycle still requires its fixed exterior arc and marking. -/
theorem sewnCrossingPeriod_log_limit (K : KernelColumns) (a₀ : CoeffSpace)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (residue : ℂ)
    {α : Type*} {F : Filter α} (τ : α → Parameter)
    (hτ : Tendsto (fun t => (τ t).value) F (𝓝 0)) :
    Tendsto (fun t => sewnCrossingPeriod K a₀ (τ t) r residue - residue * Complex.log (τ t).value)
      F (𝓝 (-2 * residue * (Real.log r : ℂ) + regularCrossingLimit a₀ r)) := by
  have hn : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 (0 : ℝ)) := by simpa using hτ.norm
  have hs := hn.eventually_lt_const hr
  have hl := (regularCrossing_tendsto K a₀ hr hr1 (fun t => (τ t).value) hτ).const_add
    (-2 * residue * (Real.log r : ℂ))
  apply hl.congr'
  filter_upwards [hs] with t ht
  unfold sewnCrossingPeriod
  rw [sewnDifferential_crossing_period (τ t) r hr hr1 ht residue _ _
    (coefficientFunction_holomorphic _ 0) (coefficientFunction_holomorphic _ 1)]
  unfold regularCrossingCorrection crossingLog coefficientPrimitive
  ring

end ArithCoh.Jorgenson.Degeneration.Fay
