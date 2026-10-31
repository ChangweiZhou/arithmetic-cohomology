import FaltingsZetaFixedClassLatticeCount
import RequestProject.Faltings.Calculus.DivisorZetaGlobalPole
import RequestProject.Faltings.Calculus.DivisorZetaMonotonic

/-! # M21d, row Z13: the class-sum assembly of Theorem 8 (abstract half)

Faltings 1984, §8, pp. 420–422 [p✓]. The divisors of one degree are split into classes. In one
class `c` they are `D = D_c + (f) − Σ λ_v F_v + C` with `f` a nonzero section modulo `K`-units
(p.420), and `⟨L, D⟩ = ⟨L, D_c⟩ + r·λ_c(f)` (p.420, bottom). The fixed-class series
`Z_c(s) = Σ_f exp(−s r λ_c(f))` has a simple pole at `n_c / r` (p.421, row Z07). "The whole sum
converges precisely where the subsums converge, and its singular behaviour is determined by these
subsums" (p.421); the uniformity behind this sentence is row Z10.

This file proves the step from these inputs to Theorem 8, for any index type.

## Main statements

* `FaltingsZetaFixedClassPole lam r n`: the Z07 conclusion of rr/FaltingsZetaFixedClassLattice.lean
  (`faltingsZeta_fixedClass_meromorphic_of_orbitCount`), stated for any height `lam` (absolute
  convergence for `Re s > n/r`, and `Z = A/(s − n/r) + G` with `G` holomorphic on
  `Re s > (n − δ)/r`). `faltingsZetaFixedClassPole_of_fundamentalRegion` derives it from the
  named input `FaltingsZetaUnitFundamentalRegion`.
* Real-axis consequences: `FaltingsZetaFixedClassPole.summable_real`,
  `FaltingsZetaFixedClassPole.residue_real` (`(s − n/r)·Z(s) → A > 0` as `s → n/r⁺`) and
  `FaltingsZetaFixedClassPole.tendsto_zero_real` (`(s − σ)·Z(s) → 0` for every `σ > n/r`).
* `faltingsZeta_sigma_pole_of_classwise` (the assembly). Data: an equivalence
  `X ≃ Σ c, Orb c`, heights `h x = base c + r·lam c q`, `h ≥ 0`, classwise poles at `n_c / r`,
  `n_c ≤ N` with equality for some class, and a summable envelope `env` with
  `(s − N/r)·exp(−s·base c)·Z_c(s) ≤ env c` on `(N/r, N/r + δ)` (Z10). Conclusion: `Σ_x exp(−s h x)`
  converges for every real `s > N/r`, and `(s − N/r)·Σ_x exp(−s h x)` tends to a positive limit
  as `s → N/r⁺`.
  The classes with `n_c < N` contribute residue `0` (proved from their continuation past `N/r`),
  the attaining class contributes `exp(−(N/r)·base c)·A_c > 0`, and Tannery's theorem
  (`divisorZeta_global_positive_residue_of_classwise`, `[src]`) adds them up.

No heat-operator spectral zeta (`Arch/*Zeta*`) is used (decision 9).
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology

namespace ArithCoh.Faltings.Zeta

open ArithCoh.Faltings.Calculus

/-! ## The Z07 conclusion for an arbitrary height -/

section FixedClassPole

variable {Q : Type*}

/-- **The Z07 conclusion** for a height `lam` on an index type `Q`: the series
`Σ_q exp(−s r lam q)` converges absolutely for `Re s > n/r`, and for some `c, δ > 0` it equals
`(n c / r)/(s − n/r) + G(s)` there, with `G` holomorphic on `Re s > (n − δ)/r`. -/
def FaltingsZetaFixedClassPole (lam : Q → ℝ) (r : ℝ) (n : ℕ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    (∀ s : ℂ, (n : ℝ) / r < s.re →
      Summable (fun q => ‖Complex.exp (-(s * r) * lam q)‖)) ∧
    (∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | ((n : ℝ) - δ) / r < s.re} ∧
      ∀ s : ℂ, (n : ℝ) / r < s.re →
        ∑' q, Complex.exp (-(s * r) * lam q) =
          (((n : ℝ) * c / r : ℝ) : ℂ) / (s - ((n : ℝ) / r : ℝ)) + G s)

theorem faltingsZeta_ofReal_exp_term (lam r s : ℝ) :
    ((Real.exp (-(s * r) * lam) : ℝ) : ℂ) =
      Complex.exp (-((s : ℂ) * (r : ℂ)) * ((lam : ℝ) : ℂ)) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

namespace FaltingsZetaFixedClassPole

variable {lam : Q → ℝ} {r : ℝ} {n : ℕ}

/-- Real-axis convergence for `s > n/r`. -/
theorem summable_real (h : FaltingsZetaFixedClassPole lam r n) {s : ℝ} (hs : (n : ℝ) / r < s) :
    Summable (fun q => Real.exp (-(s * r) * lam q)) := by
  obtain ⟨_, _, _, _, hsum, _⟩ := h
  refine (hsum (s : ℂ) (by simpa using hs)).congr (fun q => ?_)
  rw [← faltingsZeta_ofReal_exp_term, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- On the real axis, `Z(s) = A/(s − n/r) + g(s)` for `s > n/r`, with `A > 0` and `g` continuous
on `((n − δ)/r, ∞)` (`g = Re G ∘ ofReal`). -/
theorem real_decomposition (h : FaltingsZetaFixedClassPole lam r n) (hr : 0 < r) (hn : 0 < n) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∃ g : ℝ → ℝ,
      (∀ σ : ℝ, ((n : ℝ) - δ) / r < σ → ContinuousAt g σ) ∧
      ∀ s : ℝ, (n : ℝ) / r < s →
        ∑' q, Real.exp (-(s * r) * lam q) = A / (s - (n : ℝ) / r) + g s := by
  obtain ⟨c, δ, hc, hδ, _, G, hGd, hG⟩ := h
  refine ⟨(n : ℝ) * c / r, δ, div_pos (mul_pos (by exact_mod_cast hn) hc) hr, hδ,
    fun s => (G (s : ℂ)).re, ?_, ?_⟩
  · intro σ hσ
    have hopen : IsOpen {s : ℂ | ((n : ℝ) - δ) / r < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (σ : ℂ) ∈ {s : ℂ | ((n : ℝ) - δ) / r < s.re} := by simpa using hσ
    have hGc : ContinuousAt G (σ : ℂ) :=
      (hGd.differentiableAt (hopen.mem_nhds hmem)).continuousAt
    exact Complex.continuous_re.continuousAt.comp
      (hGc.comp Complex.continuous_ofReal.continuousAt)
  · intro s hs
    have hc' := hG (s : ℂ) (by simpa using hs)
    have hofReal : ((∑' q, Real.exp (-(s * r) * lam q) : ℝ) : ℂ) =
        ∑' q, Complex.exp (-((s : ℂ) * (r : ℂ)) * ((lam q : ℝ) : ℂ)) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr (fun q => faltingsZeta_ofReal_exp_term _ _ _)
    rw [← hofReal] at hc'
    have hre := congrArg Complex.re hc'
    rw [Complex.ofReal_re] at hre
    rw [hre, Complex.add_re]
    congr 1
    rw [show ((((n : ℝ) * c / r : ℝ) : ℂ) / ((s : ℂ) - (((n : ℝ) / r : ℝ) : ℂ))) =
        (((((n : ℝ) * c / r) / (s - (n : ℝ) / r)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]

/-- **The classwise residue on the real axis**: `(s − n/r)·Z(s) → A > 0` as `s → n/r⁺`. -/
theorem residue_real (h : FaltingsZetaFixedClassPole lam r n) (hr : 0 < r) (hn : 0 < n) :
    ∃ A : ℝ, 0 < A ∧
      Tendsto (fun s : ℝ => (s - (n : ℝ) / r) * ∑' q, Real.exp (-(s * r) * lam q))
        (𝓝[>] ((n : ℝ) / r)) (𝓝 A) := by
  obtain ⟨A, δ, hA, hδ, g, hg, hdec⟩ := h.real_decomposition hr hn
  refine ⟨A, hA, ?_⟩
  have hgc : ContinuousAt g ((n : ℝ) / r) :=
    hg _ (div_lt_div_of_pos_right (by linarith) hr)
  have hlim : Tendsto (fun s : ℝ => A + (s - (n : ℝ) / r) * g s) (𝓝 ((n : ℝ) / r))
      (𝓝 (A + ((n : ℝ) / r - (n : ℝ) / r) * g ((n : ℝ) / r))) :=
    tendsto_const_nhds.add ((tendsto_id.sub tendsto_const_nhds).mul hgc)
  rw [sub_self, zero_mul, add_zero] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (n : ℝ) / r < s := hs
  rw [hdec s hs']
  have hne : s - (n : ℝ) / r ≠ 0 := by linarith
  rw [mul_add, mul_div_cancel₀ _ hne]

/-- **Past the pole the class contributes no residue**: for `σ > n/r`, `(s − σ)·Z(s) → 0` as
`s → σ⁺`. -/
theorem tendsto_zero_real (h : FaltingsZetaFixedClassPole lam r n) (hr : 0 < r) (hn : 0 < n)
    {σ : ℝ} (hσ : (n : ℝ) / r < σ) :
    Tendsto (fun s : ℝ => (s - σ) * ∑' q, Real.exp (-(s * r) * lam q)) (𝓝[>] σ) (𝓝 0) := by
  obtain ⟨A, δ, _, hδ, g, hg, hdec⟩ := h.real_decomposition hr hn
  have hgc : ContinuousAt g σ :=
    hg _ (lt_trans (div_lt_div_of_pos_right (by linarith) hr) hσ)
  have hne : σ - (n : ℝ) / r ≠ 0 := by linarith
  have hZ : Tendsto (fun s : ℝ => A / (s - (n : ℝ) / r) + g s) (𝓝 σ)
      (𝓝 (A / (σ - (n : ℝ) / r) + g σ)) :=
    (tendsto_const_nhds.div (tendsto_id.sub tendsto_const_nhds) hne).add hgc
  have hlim : Tendsto (fun s : ℝ => (s - σ) * (A / (s - (n : ℝ) / r) + g s)) (𝓝 σ)
      (𝓝 ((σ - σ) * (A / (σ - (n : ℝ) / r) + g σ))) :=
    (tendsto_id.sub tendsto_const_nhds).mul hZ
  rw [sub_self, zero_mul] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : σ < s := hs
  rw [hdec s (lt_trans hσ hs')]

end FaltingsZetaFixedClassPole

/-- **Z07 from the named input `FaltingsZetaUnitFundamentalRegion`** (rr/FaltingsZetaFixedClassLatticeCount.lean),
in the form `FaltingsZetaFixedClassPole`. -/
theorem faltingsZetaFixedClassPole_of_fundamentalRegion
    {K : Type*} [Field K] [NumberField K] {M : Type*} [AddCommGroup M] [Module (NumberField.RingOfIntegers K) M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (localLog : {f : M // f ≠ 0} → NumberField.InfinitePlace K → ℝ) {S : Set E} {w n : ℕ}
    (h : FaltingsZetaUnitFundamentalRegion μ b
      (fun q => Real.exp (faltingsZetaOrbitHeight localLog q)) S (Module.finrank ℚ K) w)
    (hw : 0 < w) (hn : 0 < n) (hdim : Module.finrank ℝ E = n * Module.finrank ℚ K)
    {r : ℝ} (hr : 0 < r) :
    FaltingsZetaFixedClassPole (faltingsZetaOrbitHeight localLog) r n := by
  obtain ⟨c, δ, hc, hδ, hsum, hG, _, _⟩ :=
    faltingsZeta_fixedClass_meromorphic_of_fundamentalRegion μ b localLog h hw hn hdim hr
  exact ⟨c, δ, hc, hδ, hsum, hG⟩

end FixedClassPole

/-! ## The assembly -/

section Assembly

variable {X Cl : Type*} {Orb : Cl → Type*}

theorem faltingsZeta_exp_height_split (s b r l : ℝ) :
    Real.exp (-s * (b + r * l)) = Real.exp (-s * b) * Real.exp (-(s * r) * l) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- **Theorem 8, the class-sum assembly** (p.421–422). See the module docstring. -/
theorem faltingsZeta_sigma_pole_of_classwise
    (e : X ≃ Σ c, Orb c) (h : X → ℝ) (hh : ∀ x, 0 ≤ h x)
    (base : Cl → ℝ) (lam : ∀ c, Orb c → ℝ) {r : ℝ} (hr : 0 < r)
    (hheight : ∀ c q, h (e.symm ⟨c, q⟩) = base c + r * lam c q)
    (n : Cl → ℕ) (N : ℕ) (hn : ∀ c, 0 < n c) (hnN : ∀ c, n c ≤ N) (hattain : ∃ c, n c = N)
    (hpole : ∀ c, FaltingsZetaFixedClassPole (lam c) r (n c))
    (env : Cl → ℝ) (henv : Summable env) (δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ c s, (N : ℝ) / r < s → s < (N : ℝ) / r + δ →
      (s - (N : ℝ) / r) * (Real.exp (-s * base c) * ∑' q, Real.exp (-(s * r) * lam c q)) ≤
        env c) :
    (∀ s : ℝ, (N : ℝ) / r < s → Summable (fun x => Real.exp (-s * h x))) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto (fun s : ℝ => (s - (N : ℝ) / r) * ∑' x, Real.exp (-s * h x))
        (𝓝[>] ((N : ℝ) / r)) (𝓝 ρ) := by
  set σ : ℝ := (N : ℝ) / r with hσdef
  -- the class series
  let Z : Cl → ℝ → ℝ := fun c s => ∑' q, Real.exp (-(s * r) * lam c q)
  let T : Cl → ℝ → ℝ := fun c s => Real.exp (-s * base c) * Z c s
  let F : ℝ → (Σ c, Orb c) → ℝ := fun s p =>
    Real.exp (-s * base p.1) * Real.exp (-(s * r) * lam p.1 p.2)
  have hF : ∀ s p, Real.exp (-s * h (e.symm p)) = F s p := by
    rintro s ⟨c, q⟩
    rw [hheight]
    exact faltingsZeta_exp_height_split _ _ _ _
  have hle_n : ∀ c, (n c : ℝ) / r ≤ σ := fun c =>
    div_le_div_of_nonneg_right (by exact_mod_cast hnN c) hr.le
  have hZnonneg : ∀ c s, 0 ≤ Z c s := fun c s => tsum_nonneg (fun _ => (Real.exp_pos _).le)
  have hTnonneg : ∀ c s, 0 ≤ T c s := fun c s => mul_nonneg (Real.exp_pos _).le (hZnonneg c s)
  have hfib : ∀ s, σ < s → ∀ c, Summable (fun q => F s ⟨c, q⟩) := by
    intro s hs c
    show Summable (fun q => Real.exp (-s * base c) * Real.exp (-(s * r) * lam c q))
    exact ((hpole c).summable_real (lt_of_le_of_lt (hle_n c) hs)).mul_left _
  have hfibsum : ∀ s c, ∑' q, F s ⟨c, q⟩ = T c s := by
    intro s c
    show ∑' q, Real.exp (-s * base c) * Real.exp (-(s * r) * lam c q) =
      Real.exp (-s * base c) * ∑' q, Real.exp (-(s * r) * lam c q)
    exact tsum_mul_left
  -- on `(σ, σ + δ)`: summability over classes and the sigma decomposition
  have hTle : ∀ c s, σ < s → s < σ + δ → T c s ≤ env c / (s - σ) := by
    intro c s hs hsδ
    rw [le_div_iff₀ (by linarith), mul_comm]
    exact hbound c s hs hsδ
  have hTsum : ∀ s, σ < s → s < σ + δ → Summable (fun c => T c s) := fun s hs hsδ =>
    Summable.of_nonneg_of_le (fun c => hTnonneg c s) (fun c => hTle c s hs hsδ)
      (henv.div_const _)
  have hFsum : ∀ s, σ < s → s < σ + δ → Summable (F s) := by
    intro s hs hsδ
    refine (summable_sigma_of_nonneg (fun p => mul_nonneg (Real.exp_pos _).le
      (Real.exp_pos _).le)).mpr ⟨hfib s hs, ?_⟩
    exact (hTsum s hs hsδ).congr (fun c => (hfibsum s c).symm)
  have hXsum_near : ∀ s, σ < s → s < σ + δ → Summable (fun x => Real.exp (-s * h x)) := by
    intro s hs hsδ
    refine (e.symm.summable_iff).mp ?_
    simpa only [Function.comp_def, hF] using hFsum s hs hsδ
  have hXeq : ∀ s, σ < s → s < σ + δ → ∑' x, Real.exp (-s * h x) = ∑' c, T c s := by
    intro s hs hsδ
    rw [← e.symm.tsum_eq]
    simp only [hF]
    rw [(hFsum s hs hsδ).tsum_sigma' (hfib s hs)]
    exact tsum_congr (fun c => hfibsum s c)
  refine ⟨?_, ?_⟩
  · -- convergence for every `s > σ`, by monotonicity from `σ + δ/2`
    intro s hs
    by_cases hsδ : s < σ + δ
    · exact hXsum_near s hs hsδ
    · have h0 := hXsum_near (σ + δ / 2) (by linarith) (by linarith)
      exact arithmeticDivisorWeightedSeries_summable_of_ge h hh (by linarith) h0
  · -- classwise limits
    have hres : ∀ c, n c = N → ∃ A : ℝ, 0 < A ∧
        Tendsto (fun s : ℝ => (s - σ) * Z c s) (𝓝[>] σ) (𝓝 A) := by
      intro c hc
      obtain ⟨A, hA, hlim⟩ := (hpole c).residue_real hr (hn c)
      refine ⟨A, hA, ?_⟩
      have : (n c : ℝ) / r = σ := by rw [hσdef, hc]
      rw [this] at hlim
      exact hlim
    classical
    let A : Cl → ℝ := fun c => if hc : n c = N then Classical.choose (hres c hc) else 0
    let residue : Cl → ℝ := fun c => Real.exp (-σ * base c) * A c
    have hexp : ∀ c, Tendsto (fun s : ℝ => Real.exp (-s * base c)) (𝓝[>] σ)
        (𝓝 (Real.exp (-σ * base c))) := fun c =>
      ((Real.continuous_exp.comp ((continuous_neg.mul continuous_const))).tendsto σ).mono_left
        nhdsWithin_le_nhds
    have hClassLimit : ∀ c, Tendsto (fun s : ℝ => (s - σ) * T c s) (𝓝[>] σ)
        (𝓝 (residue c)) := by
      intro c
      have hZlim : Tendsto (fun s : ℝ => (s - σ) * Z c s) (𝓝[>] σ) (𝓝 (A c)) := by
        by_cases hc : n c = N
        · have hspec := Classical.choose_spec (hres c hc)
          simp only [A, dif_pos hc]
          exact hspec.2
        · have hlt : (n c : ℝ) / r < σ := by
            have : n c < N := lt_of_le_of_ne (hnN c) hc
            exact div_lt_div_of_pos_right (by exact_mod_cast this) hr
          simp only [A, dif_neg hc]
          exact (hpole c).tendsto_zero_real hr (hn c) hlt
      have := (hexp c).mul hZlim
      refine this.congr (fun s => ?_)
      simp only [T]
      ring
    have hUniform : ∀ᶠ s : ℝ in 𝓝[>] σ, ∀ c, ‖(s - σ) * T c s‖ ≤ env c := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith : σ < σ + δ)] with s hs c
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hs.1]) (hTnonneg c s))]
      exact hbound c s hs.1 hs.2
    have hAnonneg : ∀ c, 0 ≤ A c := by
      intro c
      by_cases hc : n c = N
      · simp only [A, dif_pos hc]
        exact (Classical.choose_spec (hres c hc)).1.le
      · simp only [A, dif_neg hc, le_refl]
    have hResidueNonneg : ∀ c, 0 ≤ residue c := fun c =>
      mul_nonneg (Real.exp_pos _).le (hAnonneg c)
    have hResidueLe : ∀ c, residue c ≤ env c := by
      intro c
      have hn' := (hClassLimit c).norm
      have hb : ‖residue c‖ ≤ env c := le_of_tendsto hn' (hUniform.mono (fun s hs => hs c))
      rwa [Real.norm_eq_abs, abs_of_nonneg (hResidueNonneg c)] at hb
    have hOnePositive : ∃ c, 0 < residue c := by
      obtain ⟨c, hc⟩ := hattain
      refine ⟨c, mul_pos (Real.exp_pos _) ?_⟩
      simp only [A, dif_pos hc]
      exact (Classical.choose_spec (hres c hc)).1
    obtain ⟨hlim, hpos⟩ := divisorZeta_global_positive_residue_of_classwise T residue env σ
      henv hClassLimit hUniform hResidueNonneg hResidueLe hOnePositive
    refine ⟨_, hpos, hlim.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by linarith : σ < σ + δ)] with s hs
    rw [hXeq s hs.1 hs.2]

end Assembly

end ArithCoh.Faltings.Zeta
