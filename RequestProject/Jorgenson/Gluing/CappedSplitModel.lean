module

public import RequestProject.Jorgenson.Gluing.CappedSplitGraph
public import RequestProject.Jorgenson.Gluing.CappedHS

/-!
# Capped splittings, part 3: the local cap-pair model (T5, capped side)

The **cap pair** of a capped base, as a local model depending only on the cap metric and the cut
radii (not on the base surface):

* `capPre`: pairs `(g₁, g₂)` of smooth functions `ℂ → ℂ` (chart coefficients in the two marked
  disks);
* `capQ wq r₁ r₂`: the energy `Σᵢ ∫_{|z|<rᵢ} wq · ⟪∂̄gᵢ, ∂̄hᵢ⟫` (`wPair` of `localDbar`);
* `capM wm r₁ r₂`: the mass `Σᵢ ∫_{|z|<rᵢ} wm · ⟪gᵢ, hᵢ⟫`;
* `capγ r₁ r₂`: the two circle traces `(capFactor rᵢ n · ĝᵢ,ₙ(rᵢ))ₙ ∈ TwoCircleTraceSpace` (the
  `NeckCircle` normalization with twist `½`, `capFactor_eq`); `ℓ²` by `exists_circleCoeff_bound`.

`capV wq wm r₁ r₂` is the graph closure (`GV`), and `capKerForm … hs` the cap-pair
`KerClosedForm` for any proof `hs` that its trace is onto. For the matched capped base the
weights are `wq = (capProfile' δ)^{-1/2}` (spin line metric) and `wm = capProfile' δ · wq`
(area × line metric), `δ = capRadius L` (`matchedWq`, `matchedWm`); these depend on `L` only, so
the cap pairs of two matched capped bases with the same `L` and radii are the **same** form.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedSplit

/-! ### Weighted pairings on a disk -/

section Pair

/-- `∫_{|z|<r} w ⟪u, v⟫`. -/
def wPair (w : ℂ → ℝ) (r : ℝ) (u v : ℂ → ℂ) : ℝ := ∫ z in ball (0 : ℂ) r, w z * ⟪u z, v z⟫_ℝ

variable {w : ℂ → ℝ} {r : ℝ} {u u' v : ℂ → ℂ}

theorem integrableOn_wPair (hw : Continuous w) (hu : Continuous u) (hv : Continuous v) :
    IntegrableOn (fun z => w z * ⟪u z, v z⟫_ℝ) (ball (0 : ℂ) r) :=
  ((hw.mul (hu.inner hv)).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
    ball_subset_closedBall

theorem wPair_add_left (hw : Continuous w) (hu : Continuous u) (hu' : Continuous u')
    (hv : Continuous v) : wPair w r (u + u') v = wPair w r u v + wPair w r u' v := by
  unfold wPair
  rw [← integral_add (integrableOn_wPair hw hu hv) (integrableOn_wPair hw hu' hv)]
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  simp only [Pi.add_apply, inner_add_left]; ring

theorem wPair_smul_left (c : ℝ) : wPair w r (c • u) v = c * wPair w r u v := by
  unfold wPair
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  simp only [Pi.smul_apply, real_inner_smul_left]; ring

theorem wPair_comm : wPair w r u v = wPair w r v u := by
  unfold wPair
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  rw [real_inner_comm]

theorem wPair_self_nonneg (hw : ∀ z, 0 ≤ w z) : 0 ≤ wPair w r u u :=
  setIntegral_nonneg measurableSet_ball fun z _ => mul_nonneg (hw z) real_inner_self_nonneg

theorem wPair_self (u : ℂ → ℂ) : wPair w r u u = ∫ z in ball (0 : ℂ) r, w z * ‖u z‖ ^ 2 := by
  unfold wPair
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  rw [real_inner_self_eq_norm_sq]

end Pair

/-! ### `localDbar` on smooth functions -/

section Dbar

theorem continuous_localDbar {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) : Continuous (localDbar g) :=
  dbarCoefficient.continuous.comp (hg.continuous_fderiv (by simp))

theorem localDbar_add_fun {g h : ℂ → ℂ} (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) :
    localDbar (g + h) = localDbar g + localDbar h := by
  funext z
  simp only [localDbar, Pi.add_apply]
  rw [fderiv_add (hg z) (hh z), map_add]

theorem localDbar_smul_fun {g : ℂ → ℂ} (hg : Differentiable ℝ g) (c : ℝ) :
    localDbar (c • g) = c • localDbar g := by
  funext z
  simp only [localDbar, Pi.smul_apply]
  rw [fderiv_const_smul (hg z) c]
  exact dbarCoefficient.map_smul_of_tower c _

end Dbar

/-! ### The predomain -/

/-- **Local sections of the cap pair**: pairs of smooth chart functions. -/
def capPre : Submodule ℝ ((ℂ → ℂ) × (ℂ → ℂ)) where
  carrier := {p | ContDiff ℝ ∞ p.1 ∧ ContDiff ℝ ∞ p.2}
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, contDiff_const⟩
  smul_mem' c _ ha := ⟨ha.1.const_smul c, ha.2.const_smul c⟩

theorem capPre_fst (x : capPre) : ContDiff ℝ ∞ x.1.1 := x.2.1
theorem capPre_snd (x : capPre) : ContDiff ℝ ∞ x.1.2 := x.2.2

theorem capPre_fst_diff (x : capPre) : Differentiable ℝ x.1.1 :=
  (capPre_fst x).differentiable (by simp)
theorem capPre_snd_diff (x : capPre) : Differentiable ℝ x.1.2 :=
  (capPre_snd x).differentiable (by simp)

/-! ### The energy and mass forms -/

section Forms

variable (wq wm : ℂ → ℝ) (r₁ r₂ : ℝ)

/-- The energy pairing on `capPre`. -/
def capQb (x y : capPre) : ℝ :=
  wPair wq r₁ (localDbar x.1.1) (localDbar y.1.1) + wPair wq r₂ (localDbar x.1.2) (localDbar y.1.2)

/-- The mass pairing on `capPre`. -/
def capMb (x y : capPre) : ℝ := wPair wm r₁ x.1.1 y.1.1 + wPair wm r₂ x.1.2 y.1.2

variable {wq wm}

theorem capQb_add_left (hw : Continuous wq) (x x' y : capPre) :
    capQb wq r₁ r₂ (x + x') y = capQb wq r₁ r₂ x y + capQb wq r₁ r₂ x' y := by
  unfold capQb
  have e1 : localDbar (x + x').1.1 = localDbar x.1.1 + localDbar x'.1.1 :=
    localDbar_add_fun (capPre_fst_diff x) (capPre_fst_diff x')
  have e2 : localDbar (x + x').1.2 = localDbar x.1.2 + localDbar x'.1.2 :=
    localDbar_add_fun (capPre_snd_diff x) (capPre_snd_diff x')
  rw [e1, e2, wPair_add_left hw (continuous_localDbar (capPre_fst x))
      (continuous_localDbar (capPre_fst x')) (continuous_localDbar (capPre_fst y)),
    wPair_add_left hw (continuous_localDbar (capPre_snd x))
      (continuous_localDbar (capPre_snd x')) (continuous_localDbar (capPre_snd y))]
  ring

theorem capQb_smul_left (c : ℝ) (x y : capPre) :
    capQb wq r₁ r₂ (c • x) y = c * capQb wq r₁ r₂ x y := by
  unfold capQb
  have e1 : localDbar (c • x).1.1 = c • localDbar x.1.1 :=
    localDbar_smul_fun (capPre_fst_diff x) c
  have e2 : localDbar (c • x).1.2 = c • localDbar x.1.2 :=
    localDbar_smul_fun (capPre_snd_diff x) c
  rw [e1, e2, wPair_smul_left, wPair_smul_left]; ring

theorem capQb_comm (x y : capPre) : capQb wq r₁ r₂ x y = capQb wq r₁ r₂ y x := by
  unfold capQb; rw [wPair_comm, wPair_comm (u := localDbar x.1.2)]

theorem capMb_add_left (hw : Continuous wm) (x x' y : capPre) :
    capMb wm r₁ r₂ (x + x') y = capMb wm r₁ r₂ x y + capMb wm r₁ r₂ x' y := by
  unfold capMb
  have e1 : (x + x').1.1 = x.1.1 + x'.1.1 := rfl
  have e2 : (x + x').1.2 = x.1.2 + x'.1.2 := rfl
  rw [e1, e2, wPair_add_left hw (capPre_fst x).continuous (capPre_fst x').continuous
      (capPre_fst y).continuous,
    wPair_add_left hw (capPre_snd x).continuous (capPre_snd x').continuous
      (capPre_snd y).continuous]
  ring

theorem capMb_smul_left (c : ℝ) (x y : capPre) :
    capMb wm r₁ r₂ (c • x) y = c * capMb wm r₁ r₂ x y := by
  unfold capMb
  have e1 : (c • x).1.1 = c • x.1.1 := rfl
  have e2 : (c • x).1.2 = c • x.1.2 := rfl
  rw [e1, e2, wPair_smul_left, wPair_smul_left]; ring

theorem capMb_comm (x y : capPre) : capMb wm r₁ r₂ x y = capMb wm r₁ r₂ y x := by
  unfold capMb; rw [wPair_comm, wPair_comm (u := x.1.2)]

/-- A symmetric bilinear form from a symmetric pairing additive and homogeneous on the left. -/
def bilinOfLeft {E : Type*} [AddCommGroup E] [Module ℝ E] (b : E → E → ℝ)
    (hadd : ∀ x x' y, b (x + x') y = b x y + b x' y) (hsmul : ∀ (c : ℝ) x y, b (c • x) y = c * b x y)
    (hcomm : ∀ x y, b x y = b y x) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ b hadd (fun c x y => by rw [hsmul]; rfl)
    (fun x y y' => by rw [hcomm, hadd, hcomm y, hcomm y'])
    (fun c x y => by rw [hcomm, hsmul, hcomm]; rfl)

theorem bilinOfLeft_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (b : E → E → ℝ) (hadd hsmul
    hcomm) (x y : E) : bilinOfLeft b hadd hsmul hcomm x y = b x y := rfl

variable (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm) (hnm : ∀ z, 0 ≤ wm z)

/-- **The cap-pair energy** as a `PosForm`. -/
def capQ : PosForm capPre where
  b := bilinOfLeft (capQb wq r₁ r₂) (capQb_add_left r₁ r₂ hcq) (capQb_smul_left r₁ r₂)
    (capQb_comm r₁ r₂)
  symm := capQb_comm r₁ r₂
  nonneg x := add_nonneg (wPair_self_nonneg hnq) (wPair_self_nonneg hnq)

/-- **The cap-pair mass** as a `PosForm`. -/
def capM : PosForm capPre where
  b := bilinOfLeft (capMb wm r₁ r₂) (capMb_add_left r₁ r₂ hcm) (capMb_smul_left r₁ r₂)
    (capMb_comm r₁ r₂)
  symm := capMb_comm r₁ r₂
  nonneg x := add_nonneg (wPair_self_nonneg hnm) (wPair_self_nonneg hnm)

theorem capQ_b (x y : capPre) : (capQ r₁ r₂ hcq hnq).b x y = capQb wq r₁ r₂ x y := rfl
theorem capM_b (x y : capPre) : (capM r₁ r₂ hcm hnm).b x y = capMb wm r₁ r₂ x y := rfl

end Forms

/-! ### The circle traces -/

section Trace

/-- The trace normalization `√(max 1 |n + ½|) · r^{1/2}` (`NeckCircle.factor` with `τ = ½`). -/
def capFactor (r : ℝ) (n : ℤ) : ℝ := Real.sqrt (traceWeight (n + 1 / 2)) * r ^ (1 / 2 : ℝ)

/-- The trace coordinates of a chart function on `|z| = r`. -/
def capCoord (r : ℝ) (g : ℂ → ℂ) (n : ℤ) : ℂ := (capFactor r n : ℂ) * circleCoeff r g n

theorem continuous_cyl_slice {g : ℂ → ℂ} (hg : Continuous g) (r : ℝ) :
    Continuous fun θ : ℝ => g (cyl (Real.log r) θ) :=
  hg.comp (continuous_cyl.comp (Continuous.prodMk_right _))

theorem capCoord_add {g h : ℂ → ℂ} (hg : Continuous g) (hh : Continuous h) (r : ℝ) (n : ℤ) :
    capCoord r (g + h) n = capCoord r g n + capCoord r h n := by
  simp only [capCoord, circleCoeff, Pi.add_apply]
  rw [fourierCoeffOn_add' (continuous_cyl_slice hg r) (continuous_cyl_slice hh r), mul_add]

theorem capCoord_smul (c : ℝ) (g : ℂ → ℂ) (r : ℝ) (n : ℤ) :
    capCoord r (c • g) n = (c : ℂ) * capCoord r g n := by
  simp only [capCoord, circleCoeff, Pi.smul_apply, Complex.real_smul]
  rw [fourierCoeffOn_const_mul']; ring

theorem memℓp_capCoord {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    Memℓp (fun n => capCoord r g n) 2 := by
  obtain ⟨C, hC, hb⟩ := exists_circleCoeff_bound (r₁ := r / 2) (r₀ := r) (r₂ := 2 * r)
    (by positivity) (by linarith) (by linarith)
  set I := ∫ z in annulus (r / 2) (2 * r), energyDensity g z
  have hb' := hb univ g isOpen_univ (subset_univ _) (hg.of_le (by simp)).contDiffOn
  refine memℓp_gen' (C := r * (3 / 2) * (C * I)) fun S => ?_
  have h := hb' S
  have hr2 : (r ^ (1 / 2 : ℝ)) ^ 2 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  calc ∑ n ∈ S, ‖capCoord r g n‖ ^ (2 : ℝ)
      = ∑ n ∈ S, r * (traceWeight (n + 1 / 2) * ‖circleCoeff r g n‖ ^ 2) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Real.rpow_two, capCoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, capFactor, mul_pow, Real.sq_sqrt (traceWeight_pos _).le, hr2]
        ring
    _ ≤ ∑ n ∈ S, r * ((3 / 2) * (traceWeight n * ‖circleCoeff r g n‖ ^ 2)) := by
        refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ hr.le
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := traceWeight_add_le n (1 / 2) (by norm_num)
        linarith
    _ = r * (3 / 2) * ∑ n ∈ S, traceWeight n * ‖circleCoeff r g n‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ r * (3 / 2) * (C * I) := mul_le_mul_of_nonneg_left h (by positivity)

/-- The trace of one smooth chart function on `|z| = r`, in `ℓ²(ℤ)`. -/
def capTrace {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) : lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun n => capCoord r g n, memℓp_capCoord hr hg⟩

theorem capTrace_apply {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    capTrace hr g hg n = capCoord r g n := rfl

variable {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

/-- **The cap-pair trace** `(γ_{r₁} g₁, γ_{r₂} g₂) ∈ TwoCircleTraceSpace`. -/
def capγ : capPre →ₗ[ℝ] TwoCircleTraceSpace where
  toFun x := WithLp.toLp 2 (up (capTrace hr₁ x.1.1 (capPre_fst x)),
    up (capTrace hr₂ x.1.2 (capPre_snd x)))
  map_add' x y := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change up (capTrace hr₁ _ (capPre_fst (x + y))) =
        up (capTrace hr₁ _ (capPre_fst x)) + up (capTrace hr₁ _ (capPre_fst y))
      refine congrArg up (lp.ext (funext fun n => ?_))
      exact capCoord_add (capPre_fst x).continuous (capPre_fst y).continuous r₁ n
    · change up (capTrace hr₂ _ (capPre_snd (x + y))) =
        up (capTrace hr₂ _ (capPre_snd x)) + up (capTrace hr₂ _ (capPre_snd y))
      refine congrArg up (lp.ext (funext fun n => ?_))
      exact capCoord_add (capPre_snd x).continuous (capPre_snd y).continuous r₂ n
  map_smul' c x := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change up (capTrace hr₁ _ (capPre_fst (c • x))) = c • up (capTrace hr₁ _ (capPre_fst x))
      rw [← up_smul]
      refine congrArg up (lp.ext (funext fun n => ?_))
      exact capCoord_smul c x.1.1 r₁ n
    · change up (capTrace hr₂ _ (capPre_snd (c • x))) = c • up (capTrace hr₂ _ (capPre_snd x))
      rw [← up_smul]
      refine congrArg up (lp.ext (funext fun n => ?_))
      exact capCoord_smul c x.1.2 r₂ n

theorem capγ_fst (x : capPre) :
    (capγ hr₁ hr₂ x).fst = up (capTrace hr₁ x.1.1 (capPre_fst x)) := rfl
theorem capγ_snd (x : capPre) :
    (capγ hr₁ hr₂ x).snd = up (capTrace hr₂ x.1.2 (capPre_snd x)) := rfl

end Trace

/-! ### The model -/

section Model

variable {wq wm : ℂ → ℝ} (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

/-- **The cap-pair energy space**: the graph closure of the local model. -/
abbrev capV := GV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂)

/-- **The cap pair as a `KerClosedForm`**, given (any proof) that its trace is onto. -/
abbrev capKerForm (hs : Function.Surjective
    (gγ (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂))) :
    KerClosedForm (capV hcq hnq hcm hnm hr₁ hr₂) TwoCircleTraceSpace :=
  graphKerForm _ _ _ hs

/-- **`ICap` for the local model**: two cap pairs with the same weights and radii are
isometric by the identity. -/
def capKerIso (hs₁ hs₂) :
    KerIso (capKerForm hcq hnq hcm hnm hr₁ hr₂ hs₁) (capKerForm hcq hnq hcm hnm hr₁ hr₂ hs₂) :=
  KerIso.refl _

end Model

/-! ### The matched-cap weights -/

/-- The spin line metric of the matched capped base on the marked disks:
`(capProfile' δ)^{-1/2}`, `δ = capRadius L`. -/
def matchedWq (L : ℝ) (z : ℂ) : ℝ := 1 / Real.sqrt (capProfile' (capRadius L) z)

/-- Area × line metric of the matched capped base on the marked disks. -/
def matchedWm (L : ℝ) (z : ℂ) : ℝ := capProfile' (capRadius L) z * matchedWq L z

theorem continuous_capProfile' (L : ℝ) : Continuous (capProfile' (capRadius L)) :=
  (capProfile'_contDiff (capRadius_pos L)).continuous

theorem continuous_matchedWq (L : ℝ) : Continuous (matchedWq L) := by
  unfold matchedWq
  refine continuous_const.div (continuous_capProfile' L).sqrt fun z => ?_
  exact (Real.sqrt_pos.2 (capProfile'_pos (capRadius_pos L) z)).ne'

theorem matchedWq_nonneg (L : ℝ) (z : ℂ) : 0 ≤ matchedWq L z := by
  unfold matchedWq; positivity

theorem continuous_matchedWm (L : ℝ) : Continuous (matchedWm L) :=
  (continuous_capProfile' L).mul (continuous_matchedWq L)

theorem matchedWm_nonneg (L : ℝ) (z : ℂ) : 0 ≤ matchedWm L z :=
  mul_nonneg (capProfile'_pos (capRadius_pos L) z).le (matchedWq_nonneg L z)

/-- **The matched cap-pair energy space** (depends on `L` and the radii only). -/
abbrev matchedCapV (L : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :=
  capV (continuous_matchedWq L) (matchedWq_nonneg L) (continuous_matchedWm L)
    (matchedWm_nonneg L) hr₁ hr₂

end ArithCoh.Jorgenson.Gluing.CappedSplit
