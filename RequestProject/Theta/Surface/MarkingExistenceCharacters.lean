module

public import RequestProject.Theta.Surface.MarkingExistenceFG
public import Mathlib.Algebra.Category.Grp.Injective
public import RequestProject.Theta.Surface.Stokes

/-!
# T6 / L1, step 2: every real character of the loop-period group is a period map

For `χ : Λ →+ ℝ`:
1. extend it to `χ' : V* →+ ℝ` (`ℝ` is divisible, hence injective: `exists_extend_character`);
2. on a finite cover `t` by chart discs with a smooth partition `ρ` subordinate to `{V' B}`, put
   `fB B = −Σ ρ_{B''} · χ' (transitionFun B'' B)`; then `fB B = F + χ' ∘ ptPsi B` for one global
   (non-smooth) `F` (`fB_eq`), so the `fB B` differ by locally constant functions, and each is `C^∞`
   on `V' B` (`fB_contDiffAt`);
3. `charForm`: the closed `C^∞` real form with `α = d fB B` on `V' B`;
4. along a chart segment, `∫ α = F(end) − F(start) + χ' (holomorphic segment functional)`
   (`charSeg_unit`, Lebesgue subdivision); summing over a loop, `F` telescopes and
   `α.chainPeriod γ = χ' (chainIntegral γ) = χ γ`.

Result: **`loopCharactersRealizable : LoopCharactersRealizable S`** (compact Hausdorff), hence
`loopLatticeRank_of_hodge` and, on `X_σ`, **`loopLatticeRank_xSigma`** (L1, unconditional).
-/

@[expose] public noncomputable section

open Set Complex Filter Metric
open scoped Topology Manifold ContDiff
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- Extension of a real character of `Λ` to an additive map on the whole dual. -/
theorem exists_extend_character (χ : loopPeriods S →+ ℝ) :
    ∃ χ' : (holForms S →ₗ[ℂ] ℂ) →+ ℝ, ∀ l : loopPeriods S, χ' l = χ l := by
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible ℝ)
    (loopPeriods S).subtype Subtype.val_injective χ
  exact ⟨h, fun l => congrArg (fun g : loopPeriods S →+ ℝ => g l) hh⟩

section Potential

variable {t : Finset (ChartBall S)} (χ' : (holForms S →ₗ[ℂ] ℂ) →+ ℝ) (ρ : t → M → ℝ)

/-- The local potentials. -/
def fB (B : ChartBall S) (x : M) : ℝ := -∑ B'' : t, ρ B'' x * χ' (transitionFun B''.1 B x)

/-- The global (non-smooth) part. -/
def fGlob (x : M) : ℝ := -∑ B'' : t, ρ B'' x * χ' (B''.1.ptPsi x)

theorem fB_eq (hρ1 : ∀ x, ∑ B : t, ρ B x = 1) (B : ChartBall S) (x : M) :
    fB χ' ρ B x = fGlob χ' ρ x + χ' (B.ptPsi x) := by
  have h1 : ∑ B'' : t, ρ B'' x * χ' (B.ptPsi x) = χ' (B.ptPsi x) := by
    rw [← Finset.sum_mul, hρ1, one_mul]
  unfold fB fGlob transitionFun
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [h1]
  ring

variable (hρs : ∀ B, ChartSmooth S (ρ B)) (hρsupp : ∀ B : t, tsupport (ρ B) ⊆ B.1.V')

include hρs hρsupp in
theorem fB_contDiffAt (B : ChartBall S) {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hx : (S.chart i).symm w ∈ B.V') :
    ContDiffAt ℝ ∞ (fB χ' ρ B ∘ (S.chart i).symm) w := by
  have hterm : ∀ B'' : t, ContDiffAt ℝ ∞
      (fun z => ρ B'' ((S.chart i).symm z) * χ' (transitionFun B''.1 B ((S.chart i).symm z))) w := by
    intro B''
    by_cases h'' : (S.chart i).symm w ∈ B''.1.V'
    · have hev := transitionFun_eventually_eq B''.1 B ⟨h'', hx⟩
      have hev' : ∀ᶠ z in 𝓝 w, transitionFun B''.1 B ((S.chart i).symm z) =
          transitionFun B''.1 B ((S.chart i).symm w) :=
        ((S.chart i).continuousAt_symm hw).eventually hev
      have hρc : ContDiffAt ℝ ∞ (ρ B'' ∘ (S.chart i).symm) w :=
        (hρs B'' i).contDiffAt ((S.chart i).open_target.mem_nhds hw)
      refine (hρc.mul (contDiffAt_const (c := χ' (transitionFun B''.1 B ((S.chart i).symm w))))
        ).congr_of_eventuallyEq ?_
      filter_upwards [hev'] with z hz
      simp only [Function.comp, hz]
    · have hz := comp_symm_eventually_zero hw (fun h => h'' (hρsupp B'' h))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hz] with z hz
      simp only [Function.comp] at hz
      simp [hz]
  have : (fB χ' ρ B ∘ (S.chart i).symm) = fun z => -∑ B'' : t,
      ρ B'' ((S.chart i).symm z) * χ' (transitionFun B''.1 B ((S.chart i).symm z)) := rfl
  rw [this]
  exact (ContDiffAt.sum fun B'' _ => hterm B'').neg

include hρs hρsupp in
/-- Two potentials have the same chart derivative where both are defined. -/
theorem fderiv_fB_eq (hρ1 : ∀ x, ∑ B : t, ρ B x = 1) (B B' : ChartBall S) {i : S.ι} {w : ℂ}
    (hw : w ∈ (S.chart i).target) (hx : (S.chart i).symm w ∈ B.V')
    (hx' : (S.chart i).symm w ∈ B'.V') :
    fderiv ℝ (fB χ' ρ B ∘ (S.chart i).symm) w = fderiv ℝ (fB χ' ρ B' ∘ (S.chart i).symm) w := by
  have hev := ((S.chart i).continuousAt_symm hw).eventually
    (transitionFun_eventually_eq B B' ⟨hx, hx'⟩)
  have heq : (fB χ' ρ B ∘ (S.chart i).symm) =ᶠ[𝓝 w] fun z => (fB χ' ρ B' ∘ (S.chart i).symm) z +
      χ' (transitionFun B B' ((S.chart i).symm w)) := by
    filter_upwards [hev] with z hz
    have h2 := congrArg χ' hz
    simp only [transitionFun, map_sub] at h2
    simp only [Function.comp, fB_eq χ' ρ hρ1, transitionFun, map_sub]
    linarith
  rw [heq.fderiv_eq, fderiv_add_const]

end Potential

/-! ### The closed form of a character -/

section Form

variable {t : Finset (ChartBall S)} (hcov : ∀ x : M, ∃ B ∈ t, x ∈ B.V)
  (χ' : (holForms S →ₗ[ℂ] ℂ) →+ ℝ) (ρ : t → M → ℝ)
  (hρ1 : ∀ x, ∑ B : t, ρ B x = 1) (hρs : ∀ B, ChartSmooth S (ρ B))
  (hρsupp : ∀ B : t, tsupport (ρ B) ⊆ B.1.V')

/-- The chosen disc at a point. -/
def selBall (x : M) : ChartBall S := (hcov x).choose

theorem selBall_mem (x : M) : selBall hcov x ∈ t := (hcov x).choose_spec.1

theorem selBall_V (x : M) : x ∈ (selBall hcov x).V := (hcov x).choose_spec.2

theorem selBall_V' (x : M) : x ∈ (selBall hcov x).V' :=
  (selBall hcov x).Kb_sub_V' ((selBall hcov x).V_sub_Kb (selBall_V hcov x))

/-- The chart coefficients of `d fB`. -/
def charCoeff (i : S.ι) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  fderiv ℝ (fB χ' ρ (selBall hcov ((S.chart i).symm w)) ∘ (S.chart i).symm) w

include hρ1 hρs hρsupp in
theorem charCoeff_eq (B : ChartBall S) {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hx : (S.chart i).symm w ∈ B.V') :
    charCoeff hcov χ' ρ i w = fderiv ℝ (fB χ' ρ B ∘ (S.chart i).symm) w :=
  fderiv_fB_eq χ' ρ hρs hρsupp hρ1 _ B hw (selBall_V' hcov _) hx

include hρ1 hρs hρsupp in
theorem charCoeff_eventuallyEq (B : ChartBall S) {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hx : (S.chart i).symm w ∈ B.V') :
    charCoeff hcov χ' ρ i =ᶠ[𝓝 w] fderiv ℝ (fB χ' ρ B ∘ (S.chart i).symm) := by
  have hopen : IsOpen ((S.chart i).target ∩ (S.chart i).symm ⁻¹' B.V') :=
    (S.chart i).continuousOn_symm.isOpen_inter_preimage (S.chart i).open_target B.isOpen_V'
  filter_upwards [hopen.mem_nhds ⟨hw, hx⟩] with z hz
  exact charCoeff_eq hcov χ' ρ hρ1 hρs hρsupp B hz.1 hz.2

include hρ1 hρs hρsupp in
theorem charCoeff_smooth (i : S.ι) :
    ContDiffOn ℝ ∞ (charCoeff hcov χ' ρ i) (S.chart i).target := by
  intro w hw
  set B := selBall hcov ((S.chart i).symm w)
  have hx := selBall_V' hcov ((S.chart i).symm w)
  have hopen : IsOpen ((S.chart i).target ∩ (S.chart i).symm ⁻¹' B.V') :=
    (S.chart i).continuousOn_symm.isOpen_inter_preimage (S.chart i).open_target B.isOpen_V'
  have hg : ContDiffOn ℝ ∞ (fB χ' ρ B ∘ (S.chart i).symm)
      ((S.chart i).target ∩ (S.chart i).symm ⁻¹' B.V') := fun z hz =>
    (fB_contDiffAt χ' ρ hρs hρsupp B hz.1 hz.2).contDiffWithinAt
  have hd := (hg.fderiv_of_isOpen hopen (m := ∞) (by simp)) w ⟨hw, hx⟩
  exact ((hd.contDiffAt (hopen.mem_nhds ⟨hw, hx⟩)).congr_of_eventuallyEq
    (charCoeff_eventuallyEq hcov χ' ρ hρ1 hρs hρsupp B hw hx)).contDiffWithinAt

include hρ1 hρs hρsupp in
theorem charCoeff_cocycle (i j : S.ι) {w : ℂ} (hw : w ∈ (transition S.chart i j).source) :
    charCoeff hcov χ' ρ i w = (charCoeff hcov χ' ρ j (transition S.chart i j w)).comp
      ((deriv (transition S.chart i j) w) • (1 : ℂ →L[ℝ] ℂ)) := by
  set T := transition S.chart i j
  set B := selBall hcov ((S.chart i).symm w)
  have hx := selBall_V' hcov ((S.chart i).symm w)
  have hTw : T w ∈ (S.chart j).target := (S.chart j).map_source hw.2
  have hsj : (S.chart j).symm (T w) = (S.chart i).symm w := (S.chart j).left_inv hw.2
  have hτ : DifferentiableAt ℂ T w :=
    ((analyticOnNhd_of_mem_complexGroupoid (S.holo i j)) w hw).differentiableAt
  have hev : (fB χ' ρ B ∘ (S.chart i).symm) =ᶠ[𝓝 w] (fB χ' ρ B ∘ (S.chart j).symm) ∘ T := by
    filter_upwards [T.open_source.mem_nhds hw] with u hu
    have h2 : (S.chart i).symm u ∈ (S.chart j).source := hu.2
    change fB χ' ρ B ((S.chart i).symm u) =
      fB χ' ρ B ((S.chart j).symm ((S.chart j) ((S.chart i).symm u)))
    rw [(S.chart j).left_inv h2]
  rw [charCoeff_eq hcov χ' ρ hρ1 hρs hρsupp B hw.1 hx,
    charCoeff_eq hcov χ' ρ hρ1 hρs hρsupp B hTw (by rw [hsj]; exact hx),
    hev.fderiv_eq, ← fderiv_eq_deriv_smul_one hτ]
  exact fderiv_comp w ((fB_contDiffAt χ' ρ hρs hρsupp B hTw (by rw [hsj]; exact hx)).differentiableAt
    (by simp)) (hτ.restrictScalars ℝ)

/-- **The closed `C^∞` form attached to a character.** -/
def charForm : SmoothRealForm S where
  coeff := charCoeff hcov χ' ρ
  smooth := charCoeff_smooth hcov χ' ρ hρ1 hρs hρsupp
  cocycle i j _ hw := charCoeff_cocycle hcov χ' ρ hρ1 hρs hρsupp i j hw

theorem charForm_isClosedForm : (charForm hcov χ' ρ hρ1 hρs hρsupp).IsClosedForm := by
  intro i w hw v v'
  set B := selBall hcov ((S.chart i).symm w)
  have hx := selBall_V' hcov ((S.chart i).symm w)
  have hg := fB_contDiffAt χ' ρ hρs hρsupp B hw hx
  change fderiv ℝ (charCoeff hcov χ' ρ i) w v v' = fderiv ℝ (charCoeff hcov χ' ρ i) w v' v
  rw [(charCoeff_eventuallyEq hcov χ' ρ hρ1 hρs hρsupp B hw hx).fderiv_eq]
  exact hg.isSymmSndFDerivAt (by simp; exact (by decide : (2 : WithTop ℕ∞) ≤ ∞)) v v'

end Form

/-! ### Periods of the character form -/

section Periods

variable {t : Finset (ChartBall S)} (hcov : ∀ x : M, ∃ B ∈ t, x ∈ B.V)
  (χ' : (holForms S →ₗ[ℂ] ℂ) →+ ℝ) (ρ : t → M → ℝ)
  (hρ1 : ∀ x, ∑ B : t, ρ B x = 1) (hρs : ∀ B, ChartSmooth S (ρ B))
  (hρsupp : ∀ B : t, tsupport (ρ B) ⊆ B.1.V')
  (i : S.ι) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
  (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target)

/-- The integral of the character form along `γ|[a, b]`. -/
def charSeg (a b : ℝ) : ℝ :=
  ∫ s in a..b, charCoeff hcov χ' ρ i (γ s) (deriv γ s)

/-- The segment identity on `[a, b]`. -/
def CharClaim (a b : ℝ) : Prop :=
  ∃ l : holForms S →ₗ[ℂ] ℂ, (∀ f, l f = segIntegral i γ a b f) ∧
    charSeg hcov χ' ρ i γ a b = fGlob χ' ρ ((S.chart i).symm (γ b)) -
      fGlob χ' ρ ((S.chart i).symm (γ a)) + χ' l

include hρ1 hρs hρsupp hγ hmem in
theorem charSeg_integrable {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => charCoeff hcov χ' ρ i (γ s) (deriv γ s))
      MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc ha hb
  exact ((((charCoeff_smooth hcov χ' ρ hρ1 hρs hρsupp i).continuousOn).comp
    hγ.continuous.continuousOn hmem).clm_apply (hγ.continuous_deriv le_rfl).continuousOn).mono hsub

include hρ1 hρs hρsupp hγ hmem in
theorem charClaim_short (B₀ : ChartBall S) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hin : ∀ s ∈ uIcc a b, (S.chart i).symm (γ s) ∈ B₀.V) :
    CharClaim hcov χ' ρ i γ a b := by
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc ha hb
  refine ⟨B₀.ptPsi ((S.chart i).symm (γ b)) - B₀.ptPsi ((S.chart i).symm (γ a)), fun f => ?_, ?_⟩
  · rw [segIntegral_short i γ hγ hmem B₀ ha hb hin f, LinearMap.sub_apply]
  · have hder : ∀ s ∈ uIcc a b, HasDerivAt (fun s => fB χ' ρ B₀ ((S.chart i).symm (γ s)))
        (charCoeff hcov χ' ρ i (γ s) (deriv γ s)) s := by
      intro s hs
      have hγs := hmem (hsub hs)
      have hV' := B₀.Kb_sub_V' (B₀.V_sub_Kb (hin s hs))
      have hd := (fB_contDiffAt χ' ρ hρs hρsupp B₀ hγs hV').differentiableAt (by simp)
      have h := hd.hasFDerivAt.comp_hasDerivAt s ((hγ.differentiable one_ne_zero s).hasDerivAt)
      rw [charCoeff_eq hcov χ' ρ hρ1 hρs hρsupp B₀ hγs hV']
      exact h
    rw [charSeg, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (charSeg_integrable hcov χ' ρ hρ1 hρs hρsupp i γ hγ hmem ha hb),
      fB_eq χ' ρ hρ1, fB_eq χ' ρ hρ1, map_sub]
    ring

include hρ1 hρs hρsupp hγ hmem in
theorem charClaim_trans {a m b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (h1 : CharClaim hcov χ' ρ i γ a m)
    (h2 : CharClaim hcov χ' ρ i γ m b) : CharClaim hcov χ' ρ i γ a b := by
  obtain ⟨l₁, hl₁, e₁⟩ := h1
  obtain ⟨l₂, hl₂, e₂⟩ := h2
  refine ⟨l₁ + l₂, fun f => ?_, ?_⟩
  · rw [LinearMap.add_apply, hl₁, hl₂]
    exact intervalIntegral.integral_add_adjacent_intervals
      (segIntegral_integrable i γ hγ hmem f ha hm) (segIntegral_integrable i γ hγ hmem f hm hb)
  · have hadd : charSeg hcov χ' ρ i γ a b = charSeg hcov χ' ρ i γ a m + charSeg hcov χ' ρ i γ m b :=
      (intervalIntegral.integral_add_adjacent_intervals
        (charSeg_integrable hcov χ' ρ hρ1 hρs hρsupp i γ hγ hmem ha hm)
        (charSeg_integrable hcov χ' ρ hρ1 hρs hρsupp i γ hγ hmem hm hb)).symm
    rw [hadd, e₁, e₂, map_add]
    ring

include hρ1 hρs hρsupp hγ hmem in
theorem charClaim_unit : CharClaim hcov χ' ρ i γ 0 1 := by
  set O : {B // B ∈ t} → Set ℝ := fun B =>
    γ ⁻¹' ((S.chart i).target ∩ (S.chart i).symm ⁻¹' B.1.V)
  have hO : ∀ B, IsOpen (O B) := fun B => ((S.chart i).continuousOn_symm.isOpen_inter_preimage
    (S.chart i).open_target B.1.isOpen_V).preimage hγ.continuous
  have hcovI : Icc (0 : ℝ) 1 ⊆ ⋃ B, O B := by
    intro s hs
    have hγs : γ s ∈ (S.chart i).target := hmem (by rwa [uIcc_of_le zero_le_one])
    obtain ⟨B, hB, hx⟩ := hcov ((S.chart i).symm (γ s))
    exact mem_iUnion.2 ⟨⟨B, hB⟩, hγs, hx⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hO hcovI
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hmemI : ∀ k : ℕ, k ≤ N + 1 → (k : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hN1).2 (by exact_mod_cast hk)⟩
  have key : ∀ k : ℕ, k ≤ N + 1 → CharClaim hcov χ' ρ i γ 0 ((k : ℝ) / (N + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div]
      exact ⟨0, fun f => by simp [segIntegral], by simp [charSeg]⟩
    | succ k ih =>
      intro hk
      have hk' : k ≤ N + 1 := by omega
      refine charClaim_trans hcov χ' ρ hρ1 hρs hρsupp i γ hγ hmem ⟨le_rfl, zero_le_one⟩
        (hmemI k hk') (hmemI _ hk) (ih hk') ?_
      obtain ⟨B₀, hB₀⟩ := hleb _ (hmemI k hk')
      refine charClaim_short hcov χ' ρ hρ1 hρs hρsupp i γ hγ hmem B₀.1 (hmemI k hk') (hmemI _ hk)
        fun s hs => ?_
      have hs' : s ∈ ball ((k : ℝ) / (N + 1)) δ := by
        rw [uIcc_of_le (by gcongr; linarith)] at hs
        rw [mem_ball, Real.dist_eq, abs_lt]
        have h1 : ((k + 1 : ℕ) : ℝ) / (N + 1) - (k : ℝ) / (N + 1) = 1 / (N + 1) := by
          push_cast; ring
        have h2 : (1 : ℝ) / (N + 1) < δ :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hN
        constructor <;> linarith [hs.1, hs.2]
      exact (hB₀ hs').2
  have := key (N + 1) le_rfl
  rwa [Nat.cast_add, Nat.cast_one, div_self hN1.ne'] at this

include hρ1 hρs hρsupp in
/-- **Loop periods of the character form.** -/
theorem charForm_chainPeriod (γ : ChartLoop S) :
    (charForm hcov χ' ρ hρ1 hρs hρsupp).chainPeriod γ.chain = χ' (chainIntegral S γ) := by
  have hseg := fun k => charClaim_unit hcov χ' ρ hρ1 hρs hρsupp (γ.chain.index k) (γ.chain.curve k)
    (γ.chain.smooth k) (γ.chain.mem k)
  choose l hl hle using hseg
  have hsum : chainIntegral S γ = ∑ k, l k := by
    refine LinearMap.ext fun f => ?_
    rw [chainIntegral_apply, ChartChain.integral, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hl k f, period]
    rfl
  set A : M → ℝ := fGlob χ' ρ
  change (∑ k, charSeg hcov χ' ρ (γ.chain.index k) (γ.chain.curve k) 0 1) = _
  simp only [hle, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum, map_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun k =>
    A ((S.chart (γ.chain.index k)).symm (γ.chain.curve k 0)))]
  have hjoin : ∀ k : Fin γ.len,
      A ((S.chart (γ.chain.index k.castSucc)).symm (γ.chain.curve k.castSucc 1)) =
      A ((S.chart (γ.chain.index k.succ)).symm (γ.chain.curve k.succ 0)) := fun k => by
    rw [γ.chain.join k]
  have hclosed :
      A ((S.chart (γ.chain.index (Fin.last γ.len))).symm (γ.chain.curve (Fin.last γ.len) 1)) =
      A ((S.chart (γ.chain.index 0)).symm (γ.chain.curve 0 0)) := by
    have := γ.closed
    unfold ChartChain.finish ChartChain.start at this
    rw [this]
  simp only [hjoin, hclosed]
  ring

end Periods

/-! ### The theorem -/

/-- **Step 2: every real character of `Λ` is the period map of a closed `C^∞` form.** -/
theorem loopCharactersRealizable [CompactSpace M] [T2Space M] : LoopCharactersRealizable S := by
  intro χ
  obtain ⟨χ', hχ'⟩ := exists_extend_character χ
  obtain ⟨t, hcov⟩ := exists_finite_cover (S := S)
  letI := atlasChartedSpace S
  haveI := atlasIsManifoldReal S
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun B : t => B.1.V') (fun B => B.1.isOpen_V') (fun p _ => by
      obtain ⟨B, hB, hx⟩ := hcov p
      exact mem_iUnion.2 ⟨⟨B, hB⟩, B.Kb_sub_V' (B.V_sub_Kb hx)⟩)
  have hρ1 : ∀ x, ∑ B : t, ρ B x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have hρs : ∀ B, ChartSmooth S (ρ B) := fun B => chartSmooth_of_contMDiff S (ρ B).contMDiff
  refine ⟨charForm hcov χ' (fun B => ρ B) hρ1 hρs hρ,
    charForm_isClosedForm hcov χ' (fun B => ρ B) hρ1 hρs hρ, fun γ => ?_⟩
  rw [charForm_chainPeriod]
  exact hχ' ⟨_, chainIntegral_mem_loopPeriods γ⟩

/-- **L1 from the Hodge input** (compact connected surface). -/
theorem loopLatticeRank_of_hodge [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
    (hH : HodgeDecompositionExistsSmooth S) : LoopLatticeRank S :=
  loopLatticeRank_of_characters loopCharactersRealizable hH

section XSigma

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1
    (ArithCoh.Archimedean.genericFibreMap C)}
  {P : ArithCoh.Archimedean.ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}

local instance charXSigmaTopology :
    TopologicalSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPointTopology C σ

/-- **L1 on `X_σ`**: the loop-period group of the partition atlas is free of rank `2g`. -/
theorem loopLatticeRank_xSigma [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)) :
    LoopLatticeRank (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) := by
  haveI := ArithCoh.Archimedean.complexRationalPoint_compactSpace C σ
  haveI := ArithCoh.Archimedean.complexRationalPoint_t2Space C σ
  exact loopLatticeRank_of_hodge (hodgeDecompositionExistsSmooth_xSigma hConnected)

end XSigma

end ArithCoh.Theta
