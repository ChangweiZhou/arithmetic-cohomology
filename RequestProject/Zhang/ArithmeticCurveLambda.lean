import RequestProject.Zhang.ArithmeticCurve
import RequestProject.Zhang.FiltrationLemma

/-!
# Zhang (1992), Theorem 2.2 in `λ` form: exponential decay of `λ(Γ(L̄^{⊗ n}))`

For a metrized line `L̄` on `Spec 𝓞_K` (`MetrizedFractionalLine`) with
`deg L̄ > 0`, Theorem 2.2 (`exists_isStrictlyEffective_of_deg_pos`) gives one
small section of `L̄^{⊗ n}`. The §5 estimate `hlD` of Theorem 1.5 needs
Zhang's `λ` of the whole lattice `Γ(L̄^{⊗ n})`, i.e. a full-rank family of
small sections. We prove:

* `exists_small_section_exp`: there are `c > 0` and `N` such that for every
  `n ≥ N`, `L̄^{⊗ n}` has a nonzero section `x` with `‖x‖_v < e^{−cn}` at every
  place. This is the quantitative Minkowski step: the box has radii
  `e^{−n s_v − cn}` and `c = deg/(2[K:ℚ])`.
* `sectionLattice L n`: the lattice `Γ(L̄^{⊗ n})` in the mixed space
  `ℝ^{r₁} × ℂ^{r₂}`, scaled at the place `v` by `e^{n s_v}`, so that the sup
  norm is `max_v ‖·‖_v` (`normAtPlace_scale`).
* **`lam_sectionLattice_le`**: `λ(Γ(L̄^{⊗ n})) ≤ B e^{−cn}` for `n ≥ N`, where
  `B = max_{j,v} |ω_j|_v` for an integral basis `(ω_j)` of `𝓞_K`. The small
  family is `x·ω_j`: it is `ℝ`-independent because the `ω_j` map to an
  `ℝ`-basis (`latticeBasis`) and multiplication by the unit
  `mixedEmbedding x` is invertible. This is a weak form of Minkowski's second
  theorem, which is all Zhang uses.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators nonZeroDivisors NNReal ENNReal
open NumberField NumberField.mixedEmbedding MeasureTheory Module

namespace ArithCoh.Zhang

open ArithCoh.Faltings.Calculus ArithCoh.Faltings.Calculus.MetrizedFractionalLine

variable {K : Type*} [Field K] [NumberField K]

/-- **Quantitative Theorem 2.2**: small sections of `L̄^{⊗ n}` with norms `< e^{−cn}`. -/
theorem exists_small_section_exp (L : MetrizedFractionalLine K) (hdeg : 0 < L.arakelovDegree) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ (L.pow n).lattice, x ≠ 0 ∧
      ∀ v, (L.pow n).sectionNorm x v < Real.exp (-c * n) := by
  classical
  set M : ℝ := ∑ v : InfinitePlace K, (v.mult : ℝ) with hMdef
  have hM : 0 < M := by
    rw [hMdef]
    have h := InfinitePlace.sum_mult_eq (K := K)
    have : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
    calc (0 : ℝ) < Module.finrank ℚ K := this
      _ = ∑ v : InfinitePlace K, (v.mult : ℝ) := by exact_mod_cast h.symm
  set d := L.arakelovDegree with hd
  set c : ℝ := d / (2 * M) with hc
  have hcpos : 0 < c := by positivity
  refine ⟨c, hcpos, ?_⟩
  set M₁ := minkowskiBound K (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) with hM₁
  have hM₁top : M₁ ≠ ⊤ := (minkowskiBound_lt_top K 1).ne
  set φ : ℝ≥0 := convexBodyLTFactor K with hφ
  have hφpos : (0 : ℝ) < φ := by
    have := one_le_convexBodyLTFactor K
    exact lt_of_lt_of_le one_pos (by exact_mod_cast this)
  set m₁ := M₁.toReal with hm₁
  have hm₁0 : 0 ≤ m₁ := ENNReal.toReal_nonneg
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (m₁ / φ + 1) / (d / 2))
  refine ⟨N, fun n hn => ?_⟩
  set S := ∑ v : InfinitePlace K, (v.mult : ℝ) * L.logScale v with hS
  set A : ℝ := ((FractionalIdeal.absNorm L.lattice : ℚ) : ℝ) with hA
  have hApos : 0 < A := by rw [hA]; exact_mod_cast L.absNorm_pos
  have hdeg' : d = -Real.log A - S := rfl
  have hexp : m₁ / φ < Real.exp (n * (d / 2)) := by
    have h1 : Real.log (m₁ / φ + 1) < n * (d / 2) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < d / 2)).mp hN
      have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (by positivity)] at h2
    linarith
  set I' : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 (L.pow n).lattice (L.pow n).lattice_ne_zero
  set f : InfinitePlace K → ℝ≥0 := fun v =>
    ⟨Real.exp (-(n * L.logScale v) - c * n), (Real.exp_pos _).le⟩
  have hvol : minkowskiBound K I' < volume (convexBodyLT K f) := by
    rw [minkowskiBound_eq, convexBodyLT_volume]
    have hnorm : (FractionalIdeal.absNorm (I' : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = A ^ n := by
      simp [I', MetrizedFractionalLine.pow, hA, map_pow]
    have hprod : ((∏ w, (f w) ^ (InfinitePlace.mult w) : ℝ≥0) : ℝ) =
        Real.exp (-(n * S) - n * (d / 2)) := by
      push_cast
      simp only [f, NNReal.coe_mk, ← Real.exp_nat_mul, ← Real.exp_sum]
      congr 1
      have hcM : c * M = d / 2 := by rw [hc]; field_simp
      calc ∑ x, (x.mult : ℝ) * (-(n * L.logScale x) - c * n)
          = -(n * ∑ x : InfinitePlace K, (x.mult : ℝ) * L.logScale x) -
              n * (c * ∑ x : InfinitePlace K, (x.mult : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
        _ = _ := by rw [← hS, ← hMdef, hcM]
    rw [hnorm, ← hM₁, ← ENNReal.ofReal_toReal hM₁top, ← hm₁,
      ← ENNReal.ofReal_mul (by positivity)]
    have : ((convexBodyLTFactor K : ℝ≥0∞) *
        ((∏ w, (f w) ^ (InfinitePlace.mult w) : ℝ≥0) : ℝ≥0∞)) =
        ENNReal.ofReal (φ * Real.exp (-(n * S) - n * (d / 2))) := by
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, hprod]
    rw [this, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hAn : 0 < A ^ n := pow_pos hApos n
    have hkey : Real.exp (n * (d / 2)) = Real.exp (-(n * S) - n * (d / 2)) / A ^ n := by
      rw [eq_div_iff hAn.ne', ← Real.exp_log hAn, ← Real.exp_add, Real.log_pow, hdeg']
      congr 1; ring
    rw [hkey, div_lt_div_iff₀ hφpos hAn] at hexp
    linarith
  obtain ⟨x, hxI, hx0, hxlt⟩ := exists_ne_zero_mem_ideal_lt K I' hvol
  refine ⟨x, hxI, hx0, fun v => ?_⟩
  have := hxlt v
  simp only [f, NNReal.coe_mk] at this
  rw [sectionNorm]
  calc v x * Real.exp ((L.pow n).logScale v)
      < Real.exp (-(n * L.logScale v) - c * n) * Real.exp ((L.pow n).logScale v) :=
        mul_lt_mul_of_pos_right this (Real.exp_pos _)
    _ = Real.exp (-c * n) := by
        rw [← Real.exp_add]; congr 1; simp [MetrizedFractionalLine.pow]; ring

/-- Scaling of the mixed space by a positive real at each place. -/
def placeScale (t : InfinitePlace K → ℝ) : mixedSpace K →ₗ[ℝ] mixedSpace K :=
  LinearMap.prodMap (LinearMap.pi fun w => t w.1 • LinearMap.proj w)
    (LinearMap.pi fun w => t w.1 • (LinearMap.proj w : ({w : InfinitePlace K // w.IsComplex} → ℂ) →ₗ[ℝ] ℂ))

theorem normAtPlace_scale (t : InfinitePlace K → ℝ) (w : InfinitePlace K) (x : mixedSpace K) :
    normAtPlace w (placeScale t x) = |t w| * normAtPlace w x := by
  unfold normAtPlace placeScale
  simp only [MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, LinearMap.prodMap_apply, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.coe_proj, Function.eval]
  split_ifs <;> simp

theorem placeScale_injective {t : InfinitePlace K → ℝ} (ht : ∀ w, t w ≠ 0) :
    Function.Injective (placeScale t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rw [← forall_normAtPlace_eq_zero_iff]
  intro w
  have := congrArg (normAtPlace w) hx
  rw [normAtPlace_scale, map_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (abs_ne_zero.mpr (ht w))

/-- `Γ(L̄^{⊗ n})` in the mixed space, scaled by `e^{n s_v}` at `v`. -/
def sectionLattice (L : MetrizedFractionalLine K) (n : ℕ) : Submodule ℤ (mixedSpace K) :=
  (((L.pow n).lattice : Submodule (𝓞 K) K).restrictScalars ℤ).map
    (((placeScale fun v => Real.exp ((L.pow n).logScale v)).restrictScalars ℤ).comp
      (mixedEmbedding K).toIntAlgHom.toLinearMap)

theorem normAtPlace_sectionLattice (L : MetrizedFractionalLine K) (n : ℕ) (x : K)
    (v : InfinitePlace K) :
    normAtPlace v (placeScale (fun v => Real.exp ((L.pow n).logScale v)) (mixedEmbedding K x)) =
      (L.pow n).sectionNorm x v := by
  rw [normAtPlace_scale, normAtPlace_apply, abs_of_pos (Real.exp_pos _), sectionNorm, mul_comm]

open scoped Classical in
/-- **Zhang, Theorem 2.2, `λ` form.** If `deg L̄ > 0` then
`λ(Γ(L̄^{⊗ n})) ≤ B e^{−cn}` for `n ≫ 0` (sup norm over the places). -/
theorem lam_sectionLattice_le (L : MetrizedFractionalLine K) (hdeg : 0 < L.arakelovDegree) :
    ∃ c > 0, ∃ B : ℝ, ∃ N : ℕ, ∀ n ≥ N, lam (sectionLattice L n) ≤ B * Real.exp (-c * n) := by
  classical
  obtain ⟨c, hc, N, hN⟩ := exists_small_section_exp L hdeg
  set ω := integralBasis K
  set B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Free.ChooseBasisIndex ℤ (𝓞 K) × InfinitePlace K =>
    p.2 (ω p.1)
  refine ⟨c, hc, B, N, fun n hn => ?_⟩
  obtain ⟨x, hxI, hx0, hxs⟩ := hN n hn
  set T := placeScale (K := K) fun v => Real.exp ((L.pow n).logScale v)
  set e := mixedEmbedding K
  -- the family `T(e(x ω_j))`
  set l : Free.ChooseBasisIndex ℤ (𝓞 K) → mixedSpace K := fun j => T (e (x * ω j))
  have hlmem : ∀ j, l j ∈ sectionLattice L n := by
    intro j
    refine ⟨x * ω j, ?_, rfl⟩
    have hω : ω j ∈ ((1 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) := by
      rw [integralBasis_apply]
      exact (FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩
    have := FractionalIdeal.mul_mem_mul hxI hω
    rwa [mul_one] at this
  -- independence
  have hmul : ∀ j, e (x * ω j) = e x * latticeBasis K j := by
    intro j; rw [map_mul, latticeBasis_apply, integralBasis_apply]
  have hunit : IsUnit (e x) := ((isUnit_iff_ne_zero.mpr hx0).map e)
  have hli : LinearIndependent ℝ l := by
    have hLmul : Function.Injective (LinearMap.mulLeft ℝ (e x)) := by
      intro a b hab
      have : e x * a = e x * b := hab
      exact hunit.mul_left_cancel this
    have h1 := (latticeBasis K).linearIndependent.map' (LinearMap.mulLeft ℝ (e x))
      (LinearMap.ker_eq_bot.mpr hLmul)
    have h2 := h1.map' T (LinearMap.ker_eq_bot.mpr
      (placeScale_injective fun w => (Real.exp_pos _).ne'))
    convert h2 using 1
    funext j
    simp only [l, Function.comp_apply, LinearMap.mulLeft_apply, hmul]
  -- full rank
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = finrank ℝ (mixedSpace K) := by
    rw [← finrank_eq_card_basis (latticeBasis K)]
  have hspan_top : Submodule.span ℝ (Set.range l) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  have hspanΓ : Submodule.span ℝ (sectionLattice L n : Set (mixedSpace K)) = ⊤ := by
    rw [eq_top_iff, ← hspan_top]
    exact Submodule.span_mono (Set.range_subset_iff.mpr hlmem)
  have hrank : finrank ℝ (Submodule.span ℝ (sectionLattice L n : Set (mixedSpace K))) =
      Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    rw [hspanΓ, finrank_top, hcard]
  let eqv := Fintype.equivFinOfCardEq hrank.symm
  -- norms
  have hnorm : ∀ j, ‖l j‖ ≤ B * Real.exp (-c * n) := by
    intro j
    rw [norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ fun v _ => ?_
    have h1 : normAtPlace v (l j) = (L.pow n).sectionNorm x v * v (ω j) := by
      simp only [l]
      rw [normAtPlace_sectionLattice, sectionNorm, sectionNorm, map_mul]; ring
    rw [h1]
    have hB : v (ω j) ≤ B := Finset.le_sup' (fun p : Free.ChooseBasisIndex ℤ (𝓞 K) × InfinitePlace K =>
      p.2 (ω p.1)) (Finset.mem_univ (j, v))
    have h0 : 0 ≤ (L.pow n).sectionNorm x v := by
      unfold sectionNorm; exact mul_nonneg (AbsoluteValue.nonneg _ _) (Real.exp_pos _).le
    calc (L.pow n).sectionNorm x v * v (ω j) ≤ Real.exp (-c * n) * B :=
          mul_le_mul (hxs v).le hB (AbsoluteValue.nonneg _ _) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  have hB0 : 0 ≤ B * Real.exp (-c * n) := (norm_nonneg _).trans (hnorm (eqv.symm ⟨0, by
    rw [hrank, hcard]; exact Module.finrank_pos⟩))
  exact lam_le_of_mem ⟨hB0, fun i => l (eqv.symm i), fun i => hlmem _,
    hli.comp _ eqv.symm.injective, fun i => hnorm _⟩

end ArithCoh.Zhang
