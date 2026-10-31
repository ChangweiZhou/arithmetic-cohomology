module

public import RequestProject.Theta.Support.ReciprocityThetaDiff

/-!
# Theta route to reciprocity, layer 3: periods of `(2πi)⁻¹ d log [θ(ℓ − e)/θ(ℓ − e')]`

* `exp_integral_of_hasDerivAt`: `g′ = ψ g` on `[0, 1]` gives `g(1) = g(0) exp ∫₀¹ ψ`;
* `segLift`: the Abel–Jacobi lift along a segment, `ℓ₀ + ∫₀ᵗ γ′ ω(γ)`;
  **`mk_segLift`**: it lifts `AJ(γ(t))` (one-segment chains and `abelJacobi_eq`);
* **`segment_exp`**: along a segment avoiding the poles, with `G(x) = θ(x − e)/θ(x − e')`,
  `G(ℓ₀ + ∫_γ ω) = G(ℓ₀) exp(2πi ∫_γ η)`;
* **`chain_exp`**: the same along a chart chain (induction on the number of segments);
* **`loop_period`**: along a closed chart loop with `∫_γ ω = a + Ωb`,
  `∫_γ η ∈ ⟨b, e − e'⟩ + ℤ` (quasi-periodicity of `θ`).
-/

@[expose] public noncomputable section

open Set Complex Filter Matrix MeasureTheory
open scoped Topology Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.Reciprocity

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta ArithCoh.Theta.NondegChainMarking

universe u w

/-! ### The multiplicative fundamental theorem of calculus -/

/-- The clamp `t ↦ max 0 (min t 1)`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_comp_clamp01 {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Icc 0 1)) :
    Continuous (fun t => ψ (clamp01 t)) :=
  hψ.comp_continuous continuous_clamp01 clamp01_mem

theorem exp_integral_of_hasDerivAt {g ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Icc 0 1))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (ψ t * g t) t) :
    g 1 = g 0 * cexp (∫ t in (0 : ℝ)..1, ψ t) := by
  set ψ' := fun t => ψ (clamp01 t)
  have hc : Continuous ψ' := continuous_comp_clamp01 hψ
  set Φ := fun t => ∫ s in (0 : ℝ)..t, ψ' s
  have hΦ : ∀ t, HasDerivAt Φ (ψ' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  set h := fun t => g t * cexp (-Φ t)
  have hh : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h 0 t := by
    intro t ht
    have h1 := (hg t ht).mul ((hΦ t).neg.cexp)
    have hψt : ψ' t = ψ t := by simp only [ψ', clamp01_of_mem ht]
    convert h1 using 1
    rw [hψt]
    ring
  have hcont : ContinuousOn h (Icc 0 1) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun t ht => (hh t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  have hΦ1 : Φ 1 = ∫ t in (0 : ℝ)..1, ψ t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [ψ', clamp01_of_mem ht]
  simp only [h, hΦ0, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hΦ1, ← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]
variable {m : NondegChainMarking S κ} {p₀ : M}

/-! ### The Abel–Jacobi lift along a segment -/

/-- The clamped integrand `γ′ ωₗ(γ)` of a segment. -/
def segIntegrand (m : NondegChainMarking S κ) (i : S.ι) (γ : ℝ → ℂ) (l : κ) (t : ℝ) : ℂ :=
  deriv γ (clamp01 t) * (m.normalizedBasis l).1 i (γ (clamp01 t))

/-- `∫₀ᵗ γ′ ω(γ)`. -/
def segInt (m : NondegChainMarking S κ) (i : S.ι) (γ : ℝ → ℂ) (t : ℝ) : κ → ℂ :=
  fun l => ∫ s in (0 : ℝ)..t, segIntegrand m i γ l s

theorem continuous_segIntegrand (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) (l : κ) :
    Continuous (segIntegrand m i γ l) := by
  have hon : ContinuousOn (fun t => deriv γ t * (m.normalizedBasis l).1 i (γ t)) (Icc 0 1) := by
    refine (hγ.continuous_deriv le_rfl).continuousOn.mul ?_
    refine (holForm_continuousOn (m.normalizedBasis l) i).comp hγ.continuous.continuousOn ?_
    intro t ht
    exact hmem (by rwa [uIcc_of_le zero_le_one])
  exact continuous_comp_clamp01 hon

theorem hasDerivAt_segInt (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) (t : ℝ) :
    HasDerivAt (segInt m i γ) (fun l => segIntegrand m i γ l t) t := by
  rw [hasDerivAt_pi]
  intro l
  have hc := continuous_segIntegrand (m := m) i hγ hmem l
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem segIntegrand_of_mem (i : S.ι) (γ : ℝ → ℂ) (l : κ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    segIntegrand m i γ l t = deriv γ t * (m.normalizedBasis l).1 i (γ t) := by
  simp only [segIntegrand, clamp01_of_mem ht]

theorem segInt_eq (i : S.ι) (γ : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (l : κ) :
    segInt m i γ t l = ∫ s in (0 : ℝ)..t, deriv γ s * (m.normalizedBasis l).1 i (γ s) := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  exact segIntegrand_of_mem i γ l ⟨hs.1, hs.2.trans ht.2⟩

/-- The one-segment chain `s ↦ γ(t s)`. -/
def truncSeg (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ChartChain S 0 where
  index _ := i
  curve _ := fun s => γ (t * s)
  smooth _ := hγ.comp (contDiff_const.mul contDiff_id)
  mem _ := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    refine hmem ?_
    rw [uIcc_of_le zero_le_one]
    exact ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
  join k := k.elim0

theorem abelJacobiVec_truncSeg (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    abelJacobiVec m.normalizedBasis (truncSeg i hγ hmem ht) = segInt m i γ t := by
  funext l
  rw [segInt_eq i γ ht l]
  change ∑ _k : Fin 1, ∫ s in (0 : ℝ)..1, deriv (fun s => γ (t * s)) s •
    (m.normalizedBasis l).1 i (γ (t * s)) = _
  rw [Fin.sum_univ_one]
  have : ∀ s, deriv (fun s => γ (t * s)) s • (m.normalizedBasis l).1 i (γ (t * s)) =
      t • ((fun u => deriv γ u * (m.normalizedBasis l).1 i (γ u)) (t * s)) := by
    intro s
    rw [deriv_comp_mul_left t γ s]
    simp only [smul_eq_mul, real_smul]
    ring
  simp_rw [this]
  rw [intervalIntegral.integral_smul]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun u => deriv γ u * (m.normalizedBasis l).1 i (γ u)) t
  simp only [mul_zero, mul_one] at h
  exact h

/-- **The segment lift lifts `AJ(γ(t))`.** -/
theorem mk_segLift (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) {ℓ₀ : κ → ℂ}
    (hℓ₀ : Jac.mk _ ℓ₀ = m.abelJacobi p₀ ((S.chart i).symm (γ 0))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Jac.mk _ (ℓ₀ + segInt m i γ t) = m.abelJacobi p₀ ((S.chart i).symm (γ t)) := by
  have hC := m.abelJacobi_eq ((S.chart i).symm (γ 0)) (truncSeg i hγ hmem ht)
    (by simp [ChartChain.start, truncSeg])
  have hfin : (truncSeg i hγ hmem ht).finish = (S.chart i).symm (γ t) := by
    simp [ChartChain.finish, truncSeg]
  rw [hfin, abelJacobiVec_truncSeg] at hC
  rw [map_add, hℓ₀, ← hC, m.abelJacobi_change_base p₀ ((S.chart i).symm (γ 0))]
  abel

/-! ### The exponential of the period along a segment -/

/-- `G(x) = θ(x − e)/θ(x − e')`. -/
def thetaRatio (m : NondegChainMarking S κ) (e e' x : κ → ℂ) : ℂ :=
  riemannTheta m.periodMatrix (x - e) / riemannTheta m.periodMatrix (x - e')

theorem theta_ne_zero_of_lift {e : κ → ℂ} {x : M} {ℓ : κ → ℂ}
    (hℓ : Jac.mk _ ℓ = m.abelJacobi p₀ x) (hx : x ∉ m.thetaZeros p₀ e) :
    riemannTheta m.periodMatrix (ℓ - e) ≠ 0 := by
  rw [Ne, ← mk_mem_thetaDivisor_iff m.isSiegel.1, map_sub, hℓ]
  exact hx

namespace ThirdData

variable (D : ThirdData m p₀)

/-- **The exponential of the period along a segment.** -/
theorem segment_exp (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target)
    (hav : ∀ t ∈ Icc (0 : ℝ) 1, (S.chart i).symm (γ t) ∉ D.poles) {ℓ₀ : κ → ℂ}
    (hℓ₀ : Jac.mk _ ℓ₀ = m.abelJacobi p₀ ((S.chart i).symm (γ 0))) :
    thetaRatio m D.e D.e' (ℓ₀ + segInt m i γ 1) =
      thetaRatio m D.e D.e' ℓ₀ *
        cexp (∫ t in (0 : ℝ)..1, deriv γ t * rawCoeff m p₀ D.e D.e' i (γ t)) := by
  have hmem' : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (S.chart i).target := fun t ht =>
    hmem (by rwa [uIcc_of_le zero_le_one])
  set ψ := fun t => deriv γ t * rawCoeff m p₀ D.e D.e' i (γ t)
  have hψ : ContinuousOn ψ (Icc 0 1) := by
    refine (hγ.continuous_deriv le_rfl).continuousOn.mul ?_
    intro t ht
    have h := D.notMem_zeros (hav t ht)
    exact ((analyticAt_rawCoeff (hmem' t ht) h.1 h.2).continuousAt.comp
      hγ.continuous.continuousAt).continuousWithinAt
  set lam := fun t => ℓ₀ + segInt m i γ t
  set g := fun t => thetaRatio m D.e D.e' (lam t)
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (ψ t * g t) t := by
    intro t ht
    have hlift := mk_segLift i hγ hmem hℓ₀ ht
    have hz := D.notMem_zeros (hav t ht)
    have h1 := theta_ne_zero_of_lift hlift hz.1
    have h2 := theta_ne_zero_of_lift hlift hz.2
    have hlamd : HasDerivAt lam (fun l => segIntegrand m i γ l t) t :=
      (hasDerivAt_segInt i hγ hmem t).const_add ℓ₀
    have hV : (fun l => segIntegrand m i γ l t) = deriv γ t • omegaVec m i (γ t) := by
      funext l
      rw [segIntegrand_of_mem i γ l ht]
      rfl
    set u := omegaVec m i (γ t)
    have hθ : ∀ e₀ : κ → ℂ, HasDerivAt (fun s => riemannTheta m.periodMatrix (lam s - e₀))
        (deriv γ t * fderiv ℂ (riemannTheta m.periodMatrix) (lam t - e₀) u) t := by
      intro e₀
      have := HasFDerivAt.comp_hasDerivAt (f := fun s => lam s - e₀) t
        (((riemannTheta_differentiable m.isSiegel.2 (lam t - e₀)).hasFDerivAt).restrictScalars ℝ)
        (hlamd.sub_const e₀)
      rw [ContinuousLinearMap.coe_restrictScalars', hV, map_smul, smul_eq_mul] at this
      exact this
    have hdiv := (hθ D.e).div (hθ D.e') h2
    have hraw := rawLog_eq_of_lift D.e D.e' hlift h1 h2 u
    have hψt : ψ t = deriv γ t * (thetaLogDeriv m.periodMatrix (lam t - D.e) u -
        thetaLogDeriv m.periodMatrix (lam t - D.e') u) := by
      rw [← hraw]
      simp only [ψ, rawCoeff, u]
    have hgt : g t = riemannTheta m.periodMatrix (lam t - D.e) /
        riemannTheta m.periodMatrix (lam t - D.e') := rfl
    have hgf : g = fun s => riemannTheta m.periodMatrix (lam s - D.e) /
        riemannTheta m.periodMatrix (lam s - D.e') := rfl
    rw [hgf]
    convert hdiv using 1
    rw [hψt, ← hgf, hgt]
    have h1' : riemannTheta m.periodMatrix (lam t - D.e) ≠ 0 := h1
    have h2' : riemannTheta m.periodMatrix (lam t - D.e') ≠ 0 := h2
    simp only [thetaLogDeriv]
    field_simp
  have := exp_integral_of_hasDerivAt hψ hg
  simp only [g, lam] at this
  rw [this]
  congr 2
  funext l
  simp only [Pi.add_apply, segInt, intervalIntegral.integral_same, add_zero]

/-- **The exponential of the period along a chart chain.** -/
theorem chain_exp : ∀ (n : ℕ) (C : ChartChain S n), D.mero.AvoidsPoles C →
    ∀ ℓ₀ : κ → ℂ, Jac.mk _ ℓ₀ = m.abelJacobi p₀ C.start →
    Jac.mk _ (ℓ₀ + abelJacobiVec m.normalizedBasis C) = m.abelJacobi p₀ C.finish ∧
      thetaRatio m D.e D.e' (ℓ₀ + abelJacobiVec m.normalizedBasis C) =
        thetaRatio m D.e D.e' ℓ₀ * cexp (2 * π * I * D.mero.chainIntegral C) := by
  -- one segment
  have hseg : ∀ (n : ℕ) (C : ChartChain S n) (k : Fin (n + 1)), D.mero.AvoidsPoles C →
      ∀ ℓ₀ : κ → ℂ, Jac.mk _ ℓ₀ = m.abelJacobi p₀ ((S.chart (C.index k)).symm (C.curve k 0)) →
      Jac.mk _ (ℓ₀ + segInt m (C.index k) (C.curve k) 1) =
          m.abelJacobi p₀ ((S.chart (C.index k)).symm (C.curve k 1)) ∧
        thetaRatio m D.e D.e' (ℓ₀ + segInt m (C.index k) (C.curve k) 1) =
          thetaRatio m D.e D.e' ℓ₀ * cexp (2 * π * I *
            ∫ t in (0 : ℝ)..1, deriv (C.curve k) t * D.mero.coeff (C.index k) (C.curve k t)) := by
    intro n C k hC ℓ₀ hℓ₀
    refine ⟨mk_segLift _ (C.smooth k) (C.mem k) hℓ₀ ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [D.segment_exp _ (C.smooth k) (C.mem k) (hC k) hℓ₀]
    congr 2
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [mero_coeff]
    have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    field_simp
  have hsegvec : ∀ (n : ℕ) (C : ChartChain S n) (k : Fin (n + 1)),
      segInt m (C.index k) (C.curve k) 1 = fun l =>
        period (holFormToDifferential S (m.normalizedBasis l)) (C.index k) (C.curve k) := by
    intro n C k
    funext l
    rw [segInt_eq _ _ ⟨zero_le_one, le_rfl⟩]
    rfl
  intro n
  induction n with
  | zero =>
    intro C hC ℓ₀ hℓ₀
    have h := hseg 0 C 0 hC ℓ₀ hℓ₀
    have hv : abelJacobiVec m.normalizedBasis C = segInt m (C.index 0) (C.curve 0) 1 := by
      rw [hsegvec]
      funext l
      change ∑ _k : Fin 1, _ = _
      rw [Fin.sum_univ_one]
      rfl
    have hci : D.mero.chainIntegral C =
        ∫ t in (0 : ℝ)..1, deriv (C.curve 0) t * D.mero.coeff (C.index 0) (C.curve 0 t) := by
      simp [MeroDiff.chainIntegral]
    rw [hv, hci]
    exact h
  | succ n ih =>
    intro C hC ℓ₀ hℓ₀
    set T := truncChain C
    have hT : D.mero.AvoidsPoles T := fun k => hC k.castSucc
    have hTs : T.start = C.start := rfl
    obtain ⟨h1, h2⟩ := ih T hT ℓ₀ hℓ₀
    set ℓ₁ := ℓ₀ + abelJacobiVec m.normalizedBasis T
    have hjoin : T.finish = (S.chart (C.index (Fin.last (n + 1)))).symm
        (C.curve (Fin.last (n + 1)) 0) := C.join (Fin.last n)
    rw [hjoin] at h1
    obtain ⟨h3, h4⟩ := hseg (n + 1) C (Fin.last (n + 1)) hC ℓ₁ h1
    have hv : abelJacobiVec m.normalizedBasis C =
        abelJacobiVec m.normalizedBasis T + segInt m (C.index (Fin.last (n + 1)))
          (C.curve (Fin.last (n + 1))) 1 := by
      rw [hsegvec]
      funext l
      simp only [abelJacobiVec, Pi.add_apply]
      exact truncChain_integral C _
    have hci : D.mero.chainIntegral C = D.mero.chainIntegral T +
        ∫ t in (0 : ℝ)..1, deriv (C.curve (Fin.last (n + 1))) t *
          D.mero.coeff (C.index (Fin.last (n + 1))) (C.curve (Fin.last (n + 1)) t) := by
      unfold MeroDiff.chainIntegral
      rw [Fin.sum_univ_castSucc]
      rfl
    have hassoc : ℓ₀ + abelJacobiVec m.normalizedBasis C =
        ℓ₁ + segInt m (C.index (Fin.last (n + 1))) (C.curve (Fin.last (n + 1))) 1 := by
      rw [hv, add_assoc]
    rw [hassoc]
    refine ⟨h3, ?_⟩
    rw [h4, h2, hci, mul_add, Complex.exp_add, mul_assoc]

/-- **The period along a closed chart loop**: if `∫_γ ω = a + Ωb` then
`∫_γ η ∈ ⟨b, e − e'⟩ + ℤ`. -/
theorem loop_period (γ : ChartLoop S) (hγ : D.mero.AvoidsPoles γ.chain) (a b : κ → ℤ)
    (hab : abelJacobiVec m.normalizedBasis γ.chain =
      intVec a + m.periodMatrix *ᵥ intVec b) :
    ∃ n : ℤ, D.mero.chainIntegral γ.chain = thetaPair (intVec b) (D.e - D.e') + n := by
  obtain ⟨ℓ₀, hℓ₀⟩ := Jac.mk_surjective _ (m.abelJacobi p₀ γ.chain.start)
  obtain ⟨-, h2⟩ := D.chain_exp _ γ.chain hγ ℓ₀ hℓ₀
  -- the start avoids the zeros
  have hst : γ.chain.start ∉ D.poles := hγ 0 0 ⟨le_rfl, zero_le_one⟩
  have hz := D.notMem_zeros hst
  have h1 := theta_ne_zero_of_lift hℓ₀ hz.1
  have h1' := theta_ne_zero_of_lift hℓ₀ hz.2
  rw [hab] at h2
  have hq : ∀ e₀ : κ → ℂ, riemannTheta m.periodMatrix (ℓ₀ + (intVec a +
      m.periodMatrix *ᵥ intVec b) - e₀) = thetaAutFactor m.periodMatrix b (ℓ₀ - e₀) *
        riemannTheta m.periodMatrix (ℓ₀ - e₀) := by
    intro e₀
    rw [← riemannTheta_add_lattice' m.isSiegel.1 a b]
    congr 1
    abel
  simp only [thetaRatio, hq] at h2
  have hA1 := thetaAutFactor_ne_zero m.periodMatrix b (ℓ₀ - D.e)
  have hA2 := thetaAutFactor_ne_zero m.periodMatrix b (ℓ₀ - D.e')
  have hexp : cexp (2 * π * I * D.mero.chainIntegral γ.chain) =
      cexp (2 * π * I * thetaPair (intVec b) (D.e - D.e')) := by
    have h3 : cexp (2 * π * I * D.mero.chainIntegral γ.chain) =
        thetaAutFactor m.periodMatrix b (ℓ₀ - D.e) / thetaAutFactor m.periodMatrix b (ℓ₀ - D.e') := by
      field_simp at h2 ⊢
      linear_combination h2.symm
    rw [h3, thetaAutFactor, thetaAutFactor, ← Complex.exp_sub]
    congr 1
    simp only [thetaPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  refine ⟨n, ?_⟩
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have : 2 * π * I * (D.mero.chainIntegral γ.chain - thetaPair (intVec b) (D.e - D.e') - n) = 0 := by
    linear_combination hn
  have := (mul_eq_zero.1 this).resolve_left hπ
  linear_combination this

end ThirdData

end ArithCoh.Theta.Reciprocity
