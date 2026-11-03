import RequestProject.Deligne.Noether.N12Summed

/-! # N12, summed form: the degree reading

* `n12_log_absNorm_eq_finsum`: `log N(J) = Σᶠ_v count_v(J) log q_v` (unique factorization);
* `n12_degree_eq_of_ord`: for `s` with `ord_v s = n_v`,
  `deg L = Σᶠ_v n_v log q_v + Σ_w ε_w (−log ‖s‖_w)`;
* `n12Summed_iff_degree`: the summed condition ⇔ (some `s` has divisor `Σ n_v v`) ∧
  `deg L = Σᶠ_v n_v log q_v + Σ_w ε_w (d_w + c)`;
* `n12Summed_const_eq`: then `c·[K:ℚ] = deg L − Σᶠ n_v log q_v − Σ_w ε_w d_w`: the constant is
  determined by each curve, and the row's content is that this normalized quantity is the same
  for all `K`, `X` (with `deg L = 13 χ(ω̂) − χ(ω̂+ω̂)` this is the arithmetic Noether formula).
-/

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ArithCoh.Parshin
open scoped nonZeroDivisors BigOperators

namespace ArithCoh.Deligne.Noether

variable {K : Type} [Field K] [NumberField K]

/-- `q_v = #(𝓞_K / v)` (the consumer's `faltingsNoetherResidueCard`, same body). -/
def n12ResidueCard (v : HeightOneSpectrum (𝓞 K)) : ℕ := Nat.card (𝓞 K ⧸ v.asIdeal)

/-- `log N(J) = Σᶠ_v count_v(J) · log q_v` (as the consumer's
`faltingsNoether_log_absNorm_eq_finsum`, reproved here). -/
theorem n12_log_absNorm_eq_finsum (J : FractionalIdeal (𝓞 K)⁰ K) (hJ : J ≠ 0) :
    Real.log (FractionalIdeal.absNorm J : ℝ) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K),
        (FractionalIdeal.count K v J : ℝ) * Real.log (n12ResidueCard v : ℝ) := by
  classical
  have hfin : (Function.support fun v : HeightOneSpectrum (𝓞 K) =>
      FractionalIdeal.count K v J).Finite := by
    have h := FractionalIdeal.finite_factors (K := K) J
    rw [Filter.eventually_cofinite] at h
    exact h
  set S := hfin.toFinset with hS
  have hmem : ∀ v, FractionalIdeal.count K v J ≠ 0 → v ∈ S := by
    intro v hv
    rw [hS, Set.Finite.mem_toFinset]
    exact hv
  have hprod : J = ∏ v ∈ S,
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K v J := by
    conv_lhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K) hJ]
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    apply hmem
    intro h0
    apply hv
    simp only [h0, zpow_zero]
  have hq : ∀ v : HeightOneSpectrum (𝓞 K),
      ((FractionalIdeal.absNorm (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
        (n12ResidueCard v : ℝ) := by
    intro v
    rw [FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  have hqpos : ∀ v : HeightOneSpectrum (𝓞 K), (n12ResidueCard v : ℝ) ≠ 0 := by
    intro v
    rw [← hq v]
    have hne : (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
      rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
      exact v.ne_bot
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hne)
  have hnorm : ((FractionalIdeal.absNorm J : ℚ) : ℝ) = ∏ v ∈ S,
      (n12ResidueCard v : ℝ) ^ FractionalIdeal.count K v J := by
    conv_lhs => rw [hprod]
    rw [map_prod, Rat.cast_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_zpow₀, Rat.cast_zpow, hq v]
  rw [hnorm, Real.log_prod (fun v _ => zpow_ne_zero _ (hqpos v)),
    finsum_eq_sum_of_support_subset (s := S)]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.log_zpow]
  · intro v hv
    rw [Function.mem_support] at hv
    apply hmem
    intro h0
    apply hv
    simp only [h0, Int.cast_zero, zero_mul]

/-- Degree through a section with the node orders. -/
theorem n12_degree_eq_of_ord {L : MetrizedFractionalLine K} {n : HeightOneSpectrum (𝓞 K) → ℕ}
    {s : K} (hs : s ≠ 0) (hord : ∀ v, n12SectionOrd L s v = (n v : ℤ)) :
    L.degree = (∑ᶠ v : HeightOneSpectrum (𝓞 K), (n v : ℝ) * Real.log (n12ResidueCard v : ℝ)) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) * -n12SectionLogNorm L s w := by
  have hJ : FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹ ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hs)
      (inv_ne_zero L.lattice_ne_zero)
  have hfin := n12_log_absNorm_eq_finsum _ hJ
  have hcount : (∑ᶠ v : HeightOneSpectrum (𝓞 K), (FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹) : ℝ) *
        Real.log (n12ResidueCard v : ℝ)) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), (n v : ℝ) * Real.log (n12ResidueCard v : ℝ) := by
    refine finsum_congr fun v => ?_
    have := hord v
    unfold n12SectionOrd at this
    rw [this]
    push_cast
    ring
  rw [← hcount, ← hfin, L.degree_eq_section hs]
  unfold MetrizedFractionalLine.finiteSectionDegree MetrizedFractionalLine.infiniteSectionLogNorm
    n12SectionLogNorm
  have hL : ((FractionalIdeal.absNorm L.lattice : ℚ) : ℝ) ≠ 0 := L.norm_pos.ne'
  have hsn : ((|Algebra.norm ℚ s| : ℚ) : ℝ) ≠ 0 := by
    have : Algebra.norm ℚ s ≠ 0 := Algebra.norm_ne_zero_iff.mpr hs
    exact_mod_cast abs_ne_zero.mpr this
  rw [map_mul, map_inv₀, FractionalIdeal.absNorm_span_singleton, Rat.cast_mul, Rat.cast_inv,
    Real.log_mul hsn (inv_ne_zero hL), Real.log_inv]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

/-- **Summed form = class condition + one degree equation.** -/
theorem n12Summed_iff_degree (L : MetrizedFractionalLine K) (n : HeightOneSpectrum (𝓞 K) → ℕ)
    (d : InfinitePlace K → ℝ) (c : ℝ) :
    N12Summed L n d c ↔ (∃ s : K, s ≠ 0 ∧ ∀ v, n12SectionOrd L s v = (n v : ℤ)) ∧
      L.degree = (∑ᶠ v : HeightOneSpectrum (𝓞 K), (n v : ℝ) * Real.log (n12ResidueCard v : ℝ)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * (d w + c) := by
  constructor
  · rintro ⟨s, hs, hord, hsum⟩
    exact ⟨⟨s, hs, hord⟩, by rw [n12_degree_eq_of_ord hs hord, hsum]⟩
  · rintro ⟨⟨s, hs, hord⟩, hdeg⟩
    refine ⟨s, hs, hord, ?_⟩
    rw [n12_degree_eq_of_ord hs hord] at hdeg
    linarith

/-- **The constant is pinned per curve**: `c · [K:ℚ] = deg L - Σᶠ n_v log q_v - Σ_w ε_w d_w`. -/
theorem n12Summed_const_eq {L : MetrizedFractionalLine K} {n : HeightOneSpectrum (𝓞 K) → ℕ}
    {d : InfinitePlace K → ℝ} {c : ℝ} (h : N12Summed L n d c) :
    c * (Module.finrank ℚ K : ℝ) = L.degree -
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), (n v : ℝ) * Real.log (n12ResidueCard v : ℝ)) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) * d w := by
  have hdeg := ((n12Summed_iff_degree L n d c).mp h).2
  have hm : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
  have hsplit : ∑ w : InfinitePlace K, (w.mult : ℝ) * (d w + c) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * d w + c * ∑ w : InfinitePlace K, (w.mult : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsplit, hm] at hdeg
  linarith

end ArithCoh.Deligne.Noether
