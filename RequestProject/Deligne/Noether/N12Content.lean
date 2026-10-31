import RequestProject.Parshin.MetrizedLine
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # N12: the logical content of the consumer's per-curve statement

The consumer row `FaltingsModuliBoundaryCoefficientsOne g N` (rr/FaltingsIfaceModuli.lean on
claude/gifted-allen-66nogn) asks, for each surface `X/𝒪_K`, for a nonzero `s ∈ K` with
`ord_v s = nodeCount v` in the Mumford line `L = λ₁^{⊗13} ⊗ λ₂^∨` of the normalization's
λ-fields, and `-log ‖s‖_w = δ(X_w) + c` at every infinite place. Here that per-curve condition
is `N12PerCurve L n d c`, with `n12SectionOrd`, `n12SectionLogNorm` having the consumer's bodies
(`faltingsNoetherSectionOrd`, `faltingsNoetherSectionLogNorm`) verbatim.

* `n12PerCurve_support_finite`: the condition forces `n` to have finite support (finitely many
  singular fibres). Every proof of N12, at any normalization, must prove this.
* `n12PerCurve_iff`: the condition holds iff `n` has finite support and the metrized line `L` is,
  after the coordinate change by some `s ∈ K^×`, exactly `O(Σ n_v v)` with metric `exp(d + c)`:
  `L.lattice = s · (∏ v^{n_v})⁻¹` and `log ‖1‖_w = -log w(s) - d_w - c`.
* `n12PerCurve_shift_iff`: once it holds for `L`, it holds for `L` with metric shifted by `φ`
  (and constant `c'`) iff `φ_w = -log w(u) + (c - c')` for a unit `u ∈ 𝓞_K^×`. So the condition
  pins the λ-metrics up to units and one constant: it is a genuine statement about the λ-fields.
-/

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ArithCoh.Parshin
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.Noether

variable {K : Type} [Field K] [NumberField K]

/-- `ord_v(s) = count_v(s · L⁻¹)` (body of the consumer's `faltingsNoetherSectionOrd`). -/
def n12SectionOrd (L : MetrizedFractionalLine K) (s : K) (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹)

/-- `log ‖s‖_w = log w(s) + log ‖1‖_w` (body of `faltingsNoetherSectionLogNorm`). -/
def n12SectionLogNorm (L : MetrizedFractionalLine K) (s : K) (w : InfinitePlace K) : ℝ :=
  Real.log (w s) + L.logMetric w

/-- The per-curve condition of `FaltingsModuliBoundaryCoefficientsOne` for one line `L`,
node count `n`, archimedean invariants `d` and constant `c`. -/
def N12PerCurve (L : MetrizedFractionalLine K) (n : HeightOneSpectrum (𝓞 K) → ℕ)
    (d : InfinitePlace K → ℝ) (c : ℝ) : Prop :=
  ∃ s : K, s ≠ 0 ∧ (∀ v, n12SectionOrd L s v = (n v : ℤ)) ∧
    ∀ w, -n12SectionLogNorm L s w = d w + c

/-- The condition forces finitely many places with nodes. -/
theorem n12PerCurve_support_finite {L : MetrizedFractionalLine K}
    {n : HeightOneSpectrum (𝓞 K) → ℕ} {d : InfinitePlace K → ℝ} {c : ℝ}
    (h : N12PerCurve L n d c) : (Function.support n).Finite := by
  obtain ⟨s, -, hord, -⟩ := h
  have hf := FractionalIdeal.finite_factors (K := K)
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹)
  rw [Filter.eventually_cofinite] at hf
  refine hf.subset fun v hv => ?_
  have h1 := hord v
  unfold n12SectionOrd at h1
  simp only [Set.mem_setOf_eq, h1]
  exact_mod_cast hv

/-- The node ideal `∏ v^{n v}`. -/
def n12NodeIdeal (n : HeightOneSpectrum (𝓞 K) → ℕ) : FractionalIdeal (𝓞 K)⁰ K :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (n v : ℤ)

theorem n12NodeIdeal_ne_zero (n : HeightOneSpectrum (𝓞 K) → ℕ) : n12NodeIdeal n ≠ 0 := by
  unfold n12NodeIdeal
  refine finprod_induction (fun I : FractionalIdeal (𝓞 K)⁰ K => I ≠ 0) one_ne_zero
    (fun _ _ hx hy => mul_ne_zero hx hy) fun v => zpow_ne_zero _ ?_
  exact FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot

omit [NumberField K] in
theorem n12_eventually_zero {n : HeightOneSpectrum (𝓞 K) → ℕ}
    (hn : (Function.support n).Finite) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, ((n v : ℕ) : ℤ) = 0 := by
  rw [Filter.eventually_cofinite]
  refine hn.subset fun v hv => ?_
  simp only [Set.mem_setOf_eq] at hv
  exact fun h0 => hv (by exact_mod_cast h0)

theorem count_n12NodeIdeal {n : HeightOneSpectrum (𝓞 K) → ℕ}
    (hn : (Function.support n).Finite) (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v (n12NodeIdeal n) = (n v : ℤ) :=
  FractionalIdeal.count_finprod K v (fun v => (n v : ℤ)) (n12_eventually_zero hn)


/-- **Characterization**: `L ≅ O(Σ n_v v)` with metric `exp(d + c)`, up to `s ∈ K^×`. -/
theorem n12PerCurve_iff (L : MetrizedFractionalLine K) (n : HeightOneSpectrum (𝓞 K) → ℕ)
    (d : InfinitePlace K → ℝ) (c : ℝ) :
    N12PerCurve L n d c ↔ (Function.support n).Finite ∧ ∃ s : K, s ≠ 0 ∧
      L.lattice = FractionalIdeal.spanSingleton (𝓞 K)⁰ s * (n12NodeIdeal n)⁻¹ ∧
      ∀ w, L.logMetric w = -Real.log (w s) - d w - c := by
  constructor
  · intro h
    have hn := n12PerCurve_support_finite h
    obtain ⟨s, hs, hord, hnorm⟩ := h
    refine ⟨hn, s, hs, ?_, fun w => ?_⟩
    · have hJ : FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹ ≠ 0 :=
        mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hs)
          (inv_ne_zero L.lattice_ne_zero)
      have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K) hJ
      have hJn : FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹ = n12NodeIdeal n := by
        rw [← hfac, n12NodeIdeal]
        refine finprod_congr fun v => ?_
        rw [show FractionalIdeal.count K v
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹) = (n v : ℤ) from hord v]
      rw [← hJn, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hs), one_mul]
    · have := hnorm w
      unfold n12SectionLogNorm at this
      linarith
  · rintro ⟨hn, s, hs, hlat, hmet⟩
    refine ⟨s, hs, fun v => ?_, fun w => ?_⟩
    · unfold n12SectionOrd
      rw [hlat, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hs), one_mul]
      exact count_n12NodeIdeal hn v
    · unfold n12SectionLogNorm
      rw [hmet w]
      ring


/-- Shift of the metric by `φ`. -/
def n12Shift (L : MetrizedFractionalLine K) (φ : InfinitePlace K → ℝ) :
    MetrizedFractionalLine K where
  lattice := L.lattice
  lattice_ne_zero := L.lattice_ne_zero
  logMetric w := L.logMetric w + φ w

/-- **Rigidity**: the metric is pinned up to `log w(u)` (`u` a unit) and one constant. -/
theorem n12PerCurve_shift_iff {L : MetrizedFractionalLine K} {n : HeightOneSpectrum (𝓞 K) → ℕ}
    {d : InfinitePlace K → ℝ} {c : ℝ} (h : N12PerCurve L n d c) (φ : InfinitePlace K → ℝ)
    (c' : ℝ) : N12PerCurve (n12Shift L φ) n d c' ↔
      ∃ u : (𝓞 K)ˣ, ∀ w, φ w = -Real.log (w ((u : 𝓞 K) : K)) + (c - c') := by
  obtain ⟨hn, s, hs, hlat, hmet⟩ := (n12PerCurve_iff L n d c).mp h
  rw [n12PerCurve_iff]
  constructor
  · rintro ⟨-, s', hs', hlat', hmet'⟩
    have hI : (n12NodeIdeal n)⁻¹ ≠ 0 := inv_ne_zero (n12NodeIdeal_ne_zero n)
    have heq : FractionalIdeal.spanSingleton (𝓞 K)⁰ s =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ s' :=
      mul_right_cancel₀ hI (hlat.symm.trans hlat')
    obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp heq
    refine ⟨z, fun w => ?_⟩
    have hz' : s' = ((z : 𝓞 K) : K) * s := by
      rw [← hz, Units.smul_def, Algebra.smul_def]
    have hzK : ((z : 𝓞 K) : K) ≠ 0 := by
      intro h0
      apply hs'
      rw [hz', h0, zero_mul]
    have hlog : Real.log (w s') = Real.log (w ((z : 𝓞 K) : K)) + Real.log (w s) := by
      rw [hz', map_mul, Real.log_mul ((map_ne_zero w).mpr hzK) ((map_ne_zero w).mpr hs)]
    have h1 := hmet' w
    have h2 := hmet w
    simp only [n12Shift] at h1
    linarith
  · rintro ⟨u, hu⟩
    have huK : ((u : 𝓞 K) : K) ≠ 0 := by
      intro h0
      have : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    refine ⟨hn, ((u : 𝓞 K) : K) * s, mul_ne_zero huK hs, ?_, fun w => ?_⟩
    · show L.lattice = _
      rw [hlat, ← FractionalIdeal.spanSingleton_mul_spanSingleton]
      congr 1
      have hunit : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) = 1 := by
        rw [← FractionalIdeal.spanSingleton_one]
        exact (FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨u⁻¹, by
          rw [Units.smul_def, Algebra.smul_def]
          change (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((u : 𝓞 K) : K) = 1
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]⟩)
      rw [hunit, one_mul]
    · simp only [n12Shift]
      rw [hmet w, hu w, map_mul,
        Real.log_mul ((map_ne_zero w).mpr huK) ((map_ne_zero w).mpr hs)]
      ring

end ArithCoh.Deligne.Noether
