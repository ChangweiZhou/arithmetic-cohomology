import RequestProject.Deligne.Noether.N12FreeLambda
import Mathlib.NumberTheory.NumberField.Units.Basic

/-! # N12, summed form: logical content (section independence)

FRR's `FaltingsModuliBoundaryCoefficientsOneSummed g N` (rr/FaltingsIfaceModuliSummed.lean,
claude/gifted-allen-66nogn 4f2c6391a) replaces the per-place norm condition by
`Σ_w ε_w (−log ‖s‖_w) = Σ_w ε_w (δ(X_w) + c)`. Per curve this is `N12Summed L n d c`.

* `n12_unit_of_sameOrd`: two sections with the same orders differ by a unit of `𝓞_K`;
* `n12_sum_log_unit`: `Σ_w ε_w log w(u) = 0` for units (product formula);
* `n12_sum_logNorm_indep`, `n12Summed_iff_of_section`: hence the summed infinite term does not
  depend on the section once its divisor is fixed. The summed form leaves no room in `s`: the
  freedom that remained after per-place rigidity (units) is exactly killed by the sum.
* `n12Summed_of_perCurve`, `n12Summed_support_finite`, `n12Summed_freeLambda_iff`: per-place ⇒
  summed; finiteness of nodal places is still forced; free λ-fields still trivialize the row.
-/

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ArithCoh.Parshin
open scoped nonZeroDivisors BigOperators

namespace ArithCoh.Deligne.Noether

variable {K : Type} [Field K] [NumberField K]

/-- The per-curve condition of `FaltingsModuliBoundaryCoefficientsOneSummed`. -/
def N12Summed (L : MetrizedFractionalLine K) (n : HeightOneSpectrum (𝓞 K) → ℕ)
    (d : InfinitePlace K → ℝ) (c : ℝ) : Prop :=
  ∃ s : K, s ≠ 0 ∧ (∀ v, n12SectionOrd L s v = (n v : ℤ)) ∧
    ∑ w : InfinitePlace K, (w.mult : ℝ) * -n12SectionLogNorm L s w =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * (d w + c)

/-- Two sections with the same orders differ by a unit. -/
theorem n12_unit_of_sameOrd {L : MetrizedFractionalLine K} {s s' : K} (hs : s ≠ 0)
    (hs' : s' ≠ 0) (h : ∀ v, n12SectionOrd L s v = n12SectionOrd L s' v) :
    ∃ u : (𝓞 K)ˣ, s' = ((u : 𝓞 K) : K) * s := by
  have hne : ∀ t : K, t ≠ 0 → FractionalIdeal.spanSingleton (𝓞 K)⁰ t * L.lattice⁻¹ ≠ 0 :=
    fun t ht => mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ht)
      (inv_ne_zero L.lattice_ne_zero)
  have heq : FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹ =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ s' * L.lattice⁻¹ := by
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K) (hne s hs),
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K) (hne s' hs')]
    exact finprod_congr fun v => by rw [show FractionalIdeal.count K v _ = _ from h v]; rfl
  obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp
    (mul_right_cancel₀ (inv_ne_zero L.lattice_ne_zero) heq)
  exact ⟨z, by rw [← hz, Units.smul_def, Algebra.smul_def]⟩

/-- Units have `Σ_w ε_w log w(u) = 0` (product formula). -/
theorem n12_sum_log_unit (u : (𝓞 K)ˣ) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((u : 𝓞 K) : K)) = 0 :=
  NumberField.Units.sum_mult_mul_log u

/-- **The infinite sum does not depend on the section** (given its orders). -/
theorem n12_sum_logNorm_indep {L : MetrizedFractionalLine K} {s s' : K} (hs : s ≠ 0)
    (hs' : s' ≠ 0) (h : ∀ v, n12SectionOrd L s v = n12SectionOrd L s' v) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * -n12SectionLogNorm L s' w =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * -n12SectionLogNorm L s w := by
  obtain ⟨u, rfl⟩ := n12_unit_of_sameOrd hs hs' h
  have huK : ((u : 𝓞 K) : K) ≠ 0 := fun h0 => hs' (by rw [h0, zero_mul])
  have hsplit : ∀ w : InfinitePlace K, (w.mult : ℝ) * -n12SectionLogNorm L (((u : 𝓞 K) : K) * s) w
      = -((w.mult : ℝ) * Real.log (w ((u : 𝓞 K) : K))) +
        (w.mult : ℝ) * -n12SectionLogNorm L s w := by
    intro w
    unfold n12SectionLogNorm
    rw [map_mul, Real.log_mul ((map_ne_zero w).mpr huK) ((map_ne_zero w).mpr hs)]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, n12_sum_log_unit, neg_zero, zero_add]

/-- Given one section `s₀` with the right orders, the summed condition is the single equation
for `s₀`: no choice of section is left. -/
theorem n12Summed_iff_of_section {L : MetrizedFractionalLine K} {n : HeightOneSpectrum (𝓞 K) → ℕ}
    {d : InfinitePlace K → ℝ} {c : ℝ} {s₀ : K} (hs₀ : s₀ ≠ 0)
    (hord : ∀ v, n12SectionOrd L s₀ v = (n v : ℤ)) :
    N12Summed L n d c ↔ ∑ w : InfinitePlace K, (w.mult : ℝ) * -n12SectionLogNorm L s₀ w =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * (d w + c) := by
  constructor
  · rintro ⟨s, hs, hord', hsum⟩
    rw [← hsum]
    exact n12_sum_logNorm_indep hs hs₀ fun v => by rw [hord, hord']
  · exact fun h => ⟨s₀, hs₀, hord, h⟩

/-- Per-place ⇒ summed. -/
theorem n12Summed_of_perCurve {L : MetrizedFractionalLine K} {n : HeightOneSpectrum (𝓞 K) → ℕ}
    {d : InfinitePlace K → ℝ} {c : ℝ} (h : N12PerCurve L n d c) : N12Summed L n d c := by
  obtain ⟨s, hs, hord, hnorm⟩ := h
  exact ⟨s, hs, hord, Finset.sum_congr rfl fun w _ => by rw [hnorm w]⟩

/-- The summed form also forces finitely many nodal places. -/
theorem n12Summed_support_finite {L : MetrizedFractionalLine K}
    {n : HeightOneSpectrum (𝓞 K) → ℕ} {d : InfinitePlace K → ℝ} {c : ℝ}
    (h : N12Summed L n d c) : (Function.support n).Finite := by
  obtain ⟨s, hs, hord, -⟩ := h
  have hf := FractionalIdeal.finite_factors (K := K)
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹)
  rw [Filter.eventually_cofinite] at hf
  refine hf.subset fun v hv => ?_
  have h1 := hord v
  unfold n12SectionOrd at h1
  simp only [Set.mem_setOf_eq, h1]
  exact_mod_cast hv

/-- At free λ-fields the summed form is equivalent to finiteness of the nodal places. -/
theorem n12Summed_freeLambda_iff (n : HeightOneSpectrum (𝓞 K) → ℕ) (d : InfinitePlace K → ℝ) :
    N12Summed (n12MumfordLine MetrizedFractionalLine.unit (n12FreeLambda2 n d)) n d 0 ↔
      (Function.support n).Finite :=
  ⟨n12Summed_support_finite, fun hn =>
    n12Summed_of_perCurve ((n12PerCurve_freeLambda_iff n d).mpr hn)⟩

end ArithCoh.Deligne.Noether
