module

public import RequestProject.Jorgenson.ForwardFiniteLatticeGaussian
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Finite-dimensional theta slices from a coercive imaginary quadratic form

Pending source candidate, outside the active library until focused checking.
This comparison constructs absolute convergence and a shift-uniform bound
for the actual complex exponential series. The coercivity inequality is
explicit; identifying it for geometric periods is a separate obligation.
No summability, theta asymptotic, or degeneration conclusion is assumed.
-/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- The actual exponential term on an arbitrary finite integer lattice. -/
def finiteThetaTerm (g : ℕ) (Q : (Fin g → ℤ) → ℂ)
    (m : Fin g → ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * Q m)

theorem finiteThetaTerm_norm (g : ℕ) (Q : (Fin g → ℤ) → ℂ)
    (m : Fin g → ℤ) :
    ‖finiteThetaTerm g Q m‖ = Real.exp (-Real.pi * (Q m).im) := by
  unfold finiteThetaTerm
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- A coercive imaginary part yields a summable translated Gaussian
majorant, including the exact normal-mode exponential factor. -/
theorem finiteThetaTerm_norm_le (g : ℕ) (Q : (Fin g → ℤ) → ℂ)
    (shift : Fin g → ℝ) (c K : ℝ)
    (hQ : ∀ m, c * (∑ i, ((m i : ℝ) + shift i) ^ 2) + K ≤ (Q m).im)
    (m : Fin g → ℤ) :
    ‖finiteThetaTerm g Q m‖ ≤
      Real.exp (-Real.pi * K) * finiteLatticeGaussian g shift c m := by
  rw [finiteThetaTerm_norm]
  unfold finiteLatticeGaussian
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonpos_left (hQ m) (neg_nonpos.mpr Real.pi_pos.le)
  convert h using 1 <;> ring

/-- Absolute convergence is proved from positivity, not included as an input. -/
theorem finiteThetaTerm_summable (g : ℕ) (Q : (Fin g → ℤ) → ℂ)
    (shift : Fin g → ℝ) (c K : ℝ) (hc : 0 < c)
    (hQ : ∀ m, c * (∑ i, ((m i : ℝ) + shift i) ^ 2) + K ≤ (Q m).im) :
    Summable (finiteThetaTerm g Q) := by
  exact ((finiteLatticeGaussian_summable g shift c hc).mul_left
    (Real.exp (-Real.pi * K))).of_norm_bounded
      (finiteThetaTerm_norm_le g Q shift c K hQ)

/-- The full infinite slice bound is uniform in its real lattice shift.
In a Schur-completed period block, shift = n*d and K = kappa*n². -/
theorem finiteTheta_tsum_uniform (g : ℕ) (Q : (Fin g → ℤ) → ℂ)
    (shift : Fin g → ℝ) (c K : ℝ) (hc : 0 < c)
    (hQ : ∀ m, c * (∑ i, ((m i : ℝ) + shift i) ^ 2) + K ≤ (Q m).im) :
    ‖∑' m : Fin g → ℤ, finiteThetaTerm g Q m‖ ≤
      Real.exp (-Real.pi * K) *
        (2 / (1 - Real.exp (-Real.pi * c))) ^ g := by
  have hsum := (finiteLatticeGaussian_summable g shift c hc).mul_left
    (Real.exp (-Real.pi * K))
  calc
    _ ≤ ∑' m : Fin g → ℤ,
        Real.exp (-Real.pi * K) * finiteLatticeGaussian g shift c m :=
      tsum_of_norm_bounded hsum.hasSum (finiteThetaTerm_norm_le g Q shift c K hQ)
    _ = Real.exp (-Real.pi * K) *
        (∑' m : Fin g → ℤ, finiteLatticeGaussian g shift c m) := by
      rw [tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (finiteLatticeGaussian_tsum_uniform g shift c hc) (Real.exp_pos _).le

/-- The genuine theta series commutes with coefficient limits under an
eventual, fixed positive Gaussian bound. This supplies the zero-mode
continuity needed for degeneration without a quantitative Lipschitz theorem. -/
theorem finiteTheta_tendsto {α : Type*} (l : Filter α) (g : ℕ)
    (Q : α → (Fin g → ℤ) → ℂ) (Q0 : (Fin g → ℤ) → ℂ)
    (shift : Fin g → ℝ) (c K : ℝ) (hc : 0 < c)
    (hQ : ∀ᶠ t in l, ∀ m,
      c * (∑ i, ((m i : ℝ) + shift i) ^ 2) + K ≤ (Q t m).im)
    (hlim : ∀ m, Tendsto (fun t => Q t m) l (𝓝 (Q0 m))) :
    Tendsto (fun t => ∑' m : Fin g → ℤ, finiteThetaTerm g (Q t) m)
      l (𝓝 (∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m)) := by
  apply tendsto_tsum_of_dominated_convergence
    ((finiteLatticeGaussian_summable g shift c hc).mul_left
      (Real.exp (-Real.pi * K)))
  · intro m
    exact (Complex.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul (hlim m))
  · filter_upwards [hQ] with t ht
    exact finiteThetaTerm_norm_le g (Q t) shift c K ht

/-- The same estimate controls the sum of absolute values, not merely
the norm of a possibly cancelling complex sum. -/
theorem finiteTheta_norm_tsum_uniform (g : ℕ) (Q : (Fin g → ℤ) → ℂ)
    (shift : Fin g → ℝ) (c K : ℝ) (hc : 0 < c)
    (hQ : ∀ m, c * (∑ i, ((m i : ℝ) + shift i) ^ 2) + K ≤ (Q m).im) :
    (∑' m : Fin g → ℤ, ‖finiteThetaTerm g Q m‖) ≤
      Real.exp (-Real.pi * K) *
        (2 / (1 - Real.exp (-Real.pi * c))) ^ g := by
  have hf := finiteThetaTerm_summable g Q shift c K hc hQ
  have hg := (finiteLatticeGaussian_summable g shift c hc).mul_left
    (Real.exp (-Real.pi * K))
  calc
    _ ≤ ∑' m : Fin g → ℤ,
        Real.exp (-Real.pi * K) * finiteLatticeGaussian g shift c m :=
      hf.norm.tsum_le_tsum (finiteThetaTerm_norm_le g Q shift c K hQ) hg
    _ = Real.exp (-Real.pi * K) *
        (∑' m : Fin g → ℤ, finiteLatticeGaussian g shift c m) := by
      rw [tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (finiteLatticeGaussian_tsum_uniform g shift c hc) (Real.exp_pos _).le

/-- Absolute convergence of all normal modes together. The transverse
shift may depend arbitrarily on the integer normal index. -/
theorem finiteTheta_all_modes_summable (g : ℕ)
    (Q : ℤ → (Fin g → ℤ) → ℂ) (shift : ℤ → Fin g → ℝ)
    (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hQ : ∀ n m, c * (∑ i, ((m i : ℝ) + shift n i) ^ 2) +
      κ * (n : ℝ) ^ 2 ≤ (Q n m).im) :
    Summable (fun p : ℤ × (Fin g → ℤ) => finiteThetaTerm g (Q p.1) p.2) := by
  have hs (n : ℤ) := finiteThetaTerm_summable g (Q n) (shift n) c
    (κ * (n : ℝ) ^ 2) hc (hQ n)
  have hnormal : Summable (fun n : ℤ => Real.exp (-Real.pi * κ * (n : ℝ) ^ 2)) := by
    convert shiftedGaussian_summable 0 κ hκ using 1
    ext n
    congr 1
    simp only [add_zero]
    ring
  have hmajor := hnormal.mul_right ((2 / (1 - Real.exp (-Real.pi * c))) ^ g)
  have hbound (n : ℤ) :
      (∑' m : Fin g → ℤ, ‖finiteThetaTerm g (Q n) m‖) ≤
        Real.exp (-Real.pi * κ * (n : ℝ) ^ 2) *
          (2 / (1 - Real.exp (-Real.pi * c))) ^ g := by
    simpa only [mul_assoc] using
      finiteTheta_norm_tsum_uniform g (Q n) (shift n) c
        (κ * (n : ℝ) ^ 2) hc (hQ n)
  have houter : Summable (fun n : ℤ =>
      ∑' m : Fin g → ℤ, ‖finiteThetaTerm g (Q n) m‖) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
      hbound hmajor
  have hnorm : Summable (fun p : ℤ × (Fin g → ℤ) =>
      ‖finiteThetaTerm g (Q p.1) p.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
      ⟨fun n => (hs n).norm, houter⟩
  exact hnorm.of_norm

/-- Fubini for the genuine finite-dimensional theta series, with its
absolute convergence derived from the explicit coercive block bound. -/
theorem finiteTheta_all_modes_fubini (g : ℕ)
    (Q : ℤ → (Fin g → ℤ) → ℂ) (shift : ℤ → Fin g → ℝ)
    (c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hQ : ∀ n m, c * (∑ i, ((m i : ℝ) + shift n i) ^ 2) +
      κ * (n : ℝ) ^ 2 ≤ (Q n m).im) :
    (∑' p : ℤ × (Fin g → ℤ), finiteThetaTerm g (Q p.1) p.2) =
      ∑' n : ℤ, ∑' m : Fin g → ℤ, finiteThetaTerm g (Q n) m := by
  exact (finiteTheta_all_modes_summable g Q shift c κ hc hκ hQ).tsum_prod

end ArithCoh.Jorgenson.ForwardThetaGaussian
