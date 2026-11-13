import FaltingsTheorem2Volume
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # R07/R10: Minkowski and the product of the per-place unit balls (M17)

Faltings, p. 407: "we are through by Minkowski's theorem if we show that for `n ≥ n₀` the volume of
`B_n` is bigger than `2^{dim_ℝ Γ(X, L^n) ⊗ ℝ} · (volume of a fundamental domain for Γ(X, L^n))`."

`B_n` (`∫ log ‖f‖_v dμ_v ≤ 0` at every `v`) contains, by Jensen (R06), the product over the
infinite places of the `L²` unit balls; that product is convex and symmetric, and Minkowski is
applied to it. Its volume is the product of the Theorem-2 volumes `V(L_v^n)` (R10).

Proved here (generic):
* `faltingsRRCor_minkowski`: Minkowski's theorem for a full `ℤ`-lattice `Λ ⊆ E`;
* `FaltingsT2VolumeData.vol_isAddHaar`: the Theorem-1 volume is a Haar measure;
* `faltingsRRCor_vol_closedBall`: `vol(closed unit ball) = V(L)`;
* `faltingsRRCor_pi_closedBall`: on `Π_v ℂ^{r}` with the product of the Theorem-1 volumes,
  the closed unit ball (the product of the `L²` unit balls) has volume `Π_v V(L_v)`;
* `faltingsRRCor_eventually_lt`: the final comparison
  `−q n² + B(n+1) + a n < −(q/2) n²` for `n ≫ 0`.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Module Set Metric

namespace ArithCoh.Faltings.RRCorollary

/-- **Minkowski** (R07) for a full `ℤ`-lattice in a finite-dimensional real normed space. -/
theorem faltingsRRCor_minkowski {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (s : Set E) (h_symm : ∀ x ∈ s, -x ∈ s)
    (h_conv : Convex ℝ s)
    (h : ENNReal.ofReal (ZLattice.covolume Λ μ) * 2 ^ finrank ℝ E < μ s) :
    ∃ x ∈ Λ, x ≠ 0 ∧ x ∈ s := by
  let b := Module.Free.chooseBasis ℤ Λ
  have fund := ZLattice.isAddFundamentalDomain b μ
  have hF : μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume Λ μ) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ fund, measureReal_def,
      ENNReal.ofReal_toReal]
    exact (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)).ne
  rw [← hF] at h
  haveI : Countable Λ.toAddSubgroup := by
    change Countable Λ
    exact Countable.of_equiv _ b.equivFun.symm.toEquiv
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := Λ.toAddSubgroup) fund h_symm h_conv h
  exact ⟨x, x.2, fun h0 => hx0 (Subtype.ext h0), hxs⟩

open ArithCoh.Faltings.Theorem2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {G : X → X → ℝ}

theorem _root_.ArithCoh.Faltings.Theorem2.FaltingsT2VolumeData.vol_isAddHaar (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ}
    (S : FaltingsT2VolumeData μ G r) : S.vol.IsAddHaarMeasure := by
  rw [S.vol_eq]
  exact Measure.IsAddHaarMeasure.smul volume (by simpa using S.scale_pos hG) ENNReal.ofReal_ne_top

/-- `vol(closed unit ball) = V(L)` (the `L²` unit ball is the closed unit ball). -/
theorem faltingsRRCor_vol_closedBall (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ}
    (S : FaltingsT2VolumeData μ G r) :
    S.vol (closedBall 0 1) = ENNReal.ofReal (faltingsT2Volume μ G S) := by
  haveI := S.vol_isAddHaar hG
  rw [faltingsT2Volume, faltingsT2_l2UnitBall_eq μ S.φ S.memLp S.orthonormal,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

/-- **R10, product form**: on `Π_v ℂ^r` with `Π_v vol_v`, the closed unit ball (= the product of
the `L²` unit balls) has volume `Π_v V(L_v)`. -/
theorem faltingsRRCor_pi_closedBall {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {ν : ∀ i, Measure (Y i)} [∀ i, IsFiniteMeasure (ν i)]
    {H : ∀ i, Y i → Y i → ℝ} (hH : ∀ i, ∀ x y, x ≠ y → 0 < H i x y) {r : ℕ}
    (S : ∀ i, FaltingsT2VolumeData (ν i) (H i) r) :
    (Measure.pi fun i => (S i).vol) (closedBall (0 : ι → EuclideanSpace ℂ (Fin r)) 1) =
      ∏ i, ENNReal.ofReal (faltingsT2Volume (ν i) (H i) (S i)) := by
  haveI := fun i => (S i).vol_isAddHaar (hH i)
  haveI : ∀ i, SigmaFinite (S i).vol := fun i => inferInstance
  rw [closedBall_pi _ zero_le_one, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => faltingsRRCor_vol_closedBall (hH i) (S i)

/-- The final comparison of exponents. -/
theorem faltingsRRCor_eventually_lt (q B a : ℝ) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      -(q * (n : ℝ) ^ 2) + B * ((n : ℝ) + 1) + a * n < -(q / 2 * (n : ℝ) ^ 2) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (4 * (|B| + |a| + 1) / q + 1)
  refine ⟨n₀, fun n hn => ?_⟩
  have hnR : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ 4 * (|B| + |a| + 1) / q := by positivity
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hbig : 4 * (|B| + |a| + 1) < q * n := by
    have : 4 * (|B| + |a| + 1) / q < n := by linarith
    rw [div_lt_iff₀ hq] at this; linarith
  have h1 : B * ((n : ℝ) + 1) ≤ |B| * (2 * n) := by
    have := le_abs_self B
    have : B * ((n : ℝ) + 1) ≤ |B| * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
    nlinarith [abs_nonneg B]
  have h2 : a * n ≤ |a| * n := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
  have h3 := mul_lt_mul_of_pos_right hbig (show (0 : ℝ) < n by linarith)
  have hsq : (n : ℝ) ^ 2 = n * n := sq _
  rw [hsq]
  nlinarith [abs_nonneg a, abs_nonneg B]

end ArithCoh.Faltings.RRCorollary
