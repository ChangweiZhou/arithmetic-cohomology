module

public import RequestProject.Jorgenson.Degeneration.TowerFay3Poincare
public import RequestProject.Jorgenson.Degeneration.TowerIntersectionSpike1
public import RequestProject.Jorgenson.Degeneration.TowerFay2Torus

/-!
# (S1) on the flat torus: smooth exactness relative to the marking loops

Base case of route D (`docs/Jorgenson/TOWER_INTERSECTION_DESIGN.md`, §3 "Base"). On the extended
flat torus atlas `torusAtlasR b hb d` every chart satisfies `(chartR i).symm z = proj (flatR i z)`
with `flatR i z = shiftR i + scaleR i · z` affine. For a closed `C^∞` real form `α`:

* `beta α : ℂ → (ℂ →L[ℝ] ℝ)`: the pull-back of `α` to the plane by `proj`
  (`beta α (flatR i z) = α_i(z) ∘ (scaleR i)⁻¹`, `beta_flatR`); it is `C^∞` (`contDiff_beta`),
  closed (`beta_closed`) and lattice periodic (`beta_add_lat`);
* `prim α = radialPrim (beta α)` is a primitive of `beta α` on `ℂ` (`hasFDerivAt_prim`, the planar
  Poincaré lemma of `TowerFay3Poincare`);
* the period of `α` along a chart segment is the difference of `prim α` at the lifted endpoints
  (`segPeriod_eq`), so the periods of `α` on the two loops of `towerTorusMarkingQ` (on `Im W = b/8`
  and `Re W = 1/4`) are `prim α (W₀ + 1) − prim α W₀` and `prim α (W₀ + i b) − prim α W₀`;
* if these vanish, `prim α` is lattice periodic and descends to `descPrim α : FlatTorus → ℝ`, a
  chart-wise primitive of `α`.

Main result: **`smoothExactRel_torus`**: (S1) for `torusAtlasR b hb d` relative to the loops
`towerTorusLoops b hb d` of the compatible marking `towerTorusMarkingQ b hb d`.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.PairTower
open ArithCoh.Jorgenson.Degeneration.TowerTorusBase ArithCoh.Jorgenson.Degeneration.TowerFay2
open ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike
open ArithCoh.Theta
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay3

variable (b : ℝ) (hb : 0 < b) (d : ℕ)

/-! ### The pull-back of a form to the plane -/

/-- The real-linear map `v ↦ (scaleR i)⁻¹ v`. -/
def scl (i : IdxR d) : ℂ →L[ℝ] ℂ := (scaleR b d i)⁻¹ • (1 : ℂ →L[ℝ] ℂ)

theorem scl_apply (i : IdxR d) (v : ℂ) : scl b d i v = (scaleR b d i)⁻¹ * v := by
  simp [scl, smul_eq_mul]

variable {b hb d}

/-- The coefficient of `α` in the chart `i`, read in the flat coordinate. -/
def liftCoeff (α : SmoothRealForm (torusAtlasR b hb d)) (i : IdxR d) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (α.coeff i z).comp (scl b d i)

variable (b hb d) in
/-- A chart around a point of the torus. -/
def cidx (P : FlatTorus) : IdxR d := Classical.choose ((torusAtlasR b hb d).cover P)

theorem cidx_spec (P : FlatTorus) : P ∈ (chartR b hb d (cidx b hb d P)).source :=
  Classical.choose_spec ((torusAtlasR b hb d).cover P)

/-- **The pull-back of `α` to the plane** by `proj`. -/
def beta (α : SmoothRealForm (torusAtlasR b hb d)) (W : ℂ) : ℂ →L[ℝ] ℝ :=
  liftCoeff α (cidx b hb d (proj b hb W)) (chartR b hb d (cidx b hb d (proj b hb W)) (proj b hb W))

variable (α : SmoothRealForm (torusAtlasR b hb d))

/-- `beta` may be computed in any chart. -/
theorem beta_eq (i : IdxR d) {W : ℂ} (h : proj b hb W ∈ (chartR b hb d i).source) :
    beta α W = liftCoeff α i (chartR b hb d i (proj b hb W)) := by
  set j := cidx b hb d (proj b hb W)
  have hj := cidx_spec (b := b) (hb := hb) (d := d) (proj b hb W)
  set z := chartR b hb d j (proj b hb W)
  have hz : z ∈ (transition (chartR b hb d) j i).source := by
    refine ⟨(chartR b hb d j).map_source hj, ?_⟩
    change (chartR b hb d j).symm z ∈ (chartR b hb d i).source
    rw [(chartR b hb d j).left_inv hj]; exact h
  have hT : transition (chartR b hb d) j i z = chartR b hb d i (proj b hb W) := by
    change chartR b hb d i ((chartR b hb d j).symm z) = _
    rw [(chartR b hb d j).left_inv hj]
  have hc := α.cocycle j i z hz
  change liftCoeff α j z = _
  unfold liftCoeff
  rw [hc]
  change ((α.coeff i (transition (chartR b hb d) j i z)).comp
      ((deriv (transition (chartR b hb d) j i) z) • (1 : ℂ →L[ℝ] ℂ))).comp (scl b d j) = _
  rw [hT, transitionR_deriv b hb d j i hz]
  ext v
  have hsj := scaleR_ne_zero b hb d j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, scl_apply, smul_eq_mul]
  congr 1
  field_simp

/-- `beta` is lattice periodic. -/
theorem beta_add_lat {W l : ℂ} (hl : l ∈ (lat b hb).lattice) : beta α (W + l) = beta α W := by
  have : proj b hb (W + l) = proj b hb W :=
    ((proj_eq_proj_iff b hb).mpr (by simpa using hl)).symm
  unfold beta
  rw [this]

/-- `beta` at a lifted chart point. -/
theorem beta_flatR (i : IdxR d) {z : ℂ} (hz : z ∈ (chartR b hb d i).target) :
    beta α (flatR b d i z) = liftCoeff α i z := by
  have h1 : proj b hb (flatR b d i z) = (chartR b hb d i).symm z := (chartR_symm b hb d i z).symm
  rw [beta_eq α i (by rw [h1]; exact (chartR b hb d i).map_target hz), h1,
    (chartR b hb d i).right_inv hz]

/-- Near a point of a chart domain, the chart read through `proj` is affine. -/
theorem chart_proj_eventually (i : IdxR d) {W₀ : ℂ}
    (h : proj b hb W₀ ∈ (chartR b hb d i).source) :
    ∃ e : ℂ, scl b d i W₀ + e = chartR b hb d i (proj b hb W₀) ∧
      ∀ᶠ W in 𝓝 W₀, proj b hb W ∈ (chartR b hb d i).source ∧
        chartR b hb d i (proj b hb W) = scl b d i W + e := by
  set c := flatR b d i (chartR b hb d i (proj b hb W₀)) - W₀
  have hsrc : ∀ᶠ W in 𝓝 W₀, proj b hb W ∈ (chartR b hb d i).source :=
    (continuous_proj b hb).continuousAt.preimage_mem_nhds
      ((chartR b hb d i).open_source.mem_nhds h)
  have hcont : ContinuousAt (fun W => flatR b d i (chartR b hb d i (proj b hb W)) - W) W₀ :=
    (((continuous_flatR b d i).continuousAt.comp
      (((chartR b hb d i).continuousAt h).comp (continuous_proj b hb).continuousAt))).sub
      continuousAt_id
  have hl := eventually_const_of_lat b hb hcont (by
    filter_upwards [hsrc] with W hW
    exact (proj_eq_proj_iff b hb).mp (proj_flatR_chart b hb d i hW).symm)
  have hs := scaleR_ne_zero b hb d i
  have key : ∀ W, flatR b d i (chartR b hb d i (proj b hb W)) - W = c →
      chartR b hb d i (proj b hb W) = scl b d i W + (c - shiftR b d i) / scaleR b d i := by
    intro W hW
    rw [scl_apply]
    unfold flatR at hW
    field_simp
    linear_combination hW
  refine ⟨(c - shiftR b d i) / scaleR b d i, (key W₀ rfl).symm, ?_⟩
  filter_upwards [hsrc, hl] with W hW hW'
  exact ⟨hW, key W hW'⟩

/-- The coefficient read in the flat coordinate is `C^∞` on the chart target. -/
theorem liftCoeff_contDiffOn (i : IdxR d) :
    ContDiffOn ℝ ∞ (liftCoeff α i) (chartR b hb d i).target := by
  have : liftCoeff α i = fun z =>
      ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (scl b d i)) (α.coeff i z) := by
    funext z; rfl
  rw [this]
  exact ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (scl b d i)).contDiff.comp_contDiffOn
    (α.smooth i)

/-- Locally, `beta` is a chart coefficient composed with an affine map. -/
theorem beta_local (W₀ : ℂ) : ∃ (i : IdxR d) (e : ℂ),
    scl b d i W₀ + e ∈ (chartR b hb d i).target ∧
      beta α =ᶠ[𝓝 W₀] fun W => liftCoeff α i (scl b d i W + e) := by
  set i := cidx b hb d (proj b hb W₀)
  have hi := cidx_spec (b := b) (hb := hb) (d := d) (proj b hb W₀)
  obtain ⟨e, he, hev⟩ := chart_proj_eventually i hi
  refine ⟨i, e, he ▸ (chartR b hb d i).map_source hi, ?_⟩
  filter_upwards [hev] with W ⟨hW, hW'⟩
  rw [beta_eq α i hW, hW']

theorem contDiff_beta : ContDiff ℝ ∞ (beta α) := by
  rw [contDiff_iff_contDiffAt]
  intro W₀
  obtain ⟨i, e, hmem, hev⟩ := beta_local α W₀
  have h1 : ContDiffAt ℝ ∞ (liftCoeff α i) (scl b d i W₀ + e) :=
    (liftCoeff_contDiffOn α i).contDiffAt ((chartR b hb d i).open_target.mem_nhds hmem)
  have h2 : ContDiffAt ℝ ∞ (fun W => scl b d i W + e) W₀ :=
    ((scl b d i).contDiff.add contDiff_const).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (liftCoeff α i ∘ fun W => scl b d i W + e) W₀ :=
    ContDiffAt.comp (g := liftCoeff α i) W₀ h1 h2
  exact h3.congr_of_eventuallyEq hev

/-- **`beta` of a closed form is closed.** -/
theorem beta_closed (hα : α.IsClosedForm) (W v w : ℂ) :
    fderiv ℝ (beta α) W v w = fderiv ℝ (beta α) W w v := by
  obtain ⟨i, e, hmem, hev⟩ := beta_local α W
  have hd : DifferentiableAt ℝ (α.coeff i) (scl b d i W + e) :=
    ((α.smooth i).contDiffAt ((chartR b hb d i).open_target.mem_nhds hmem)).differentiableAt
      (by simp)
  have hA : HasFDerivAt (fun W => scl b d i W + e) (scl b d i) W :=
    (scl b d i).hasFDerivAt.add_const e
  have hL : HasFDerivAt (fun W => liftCoeff α i (scl b d i W + e))
      (((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (scl b d i)).comp
        ((fderiv ℝ (α.coeff i) (scl b d i W + e)).comp (scl b d i))) W := by
    have h := ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (scl b d i)).hasFDerivAt.comp W
      (hd.hasFDerivAt.comp W hA)
    exact h
  rw [hev.fderiv_eq, hL.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  exact hα i _ hmem _ _

/-! ### The primitive on the plane -/

/-- **The primitive of `beta α` on the plane.** -/
def prim : ℂ → ℝ := radialPrim (beta α)

theorem hasFDerivAt_prim (hα : α.IsClosedForm) (W : ℂ) :
    HasFDerivAt (prim α) (beta α W) W :=
  hasFDerivAt_radialPrim ((contDiff_beta α).of_le (by simp)) (beta_closed α hα) W

/-- **The period of `α` along a chart segment** is the difference of `prim α` at the lifted
endpoints. -/
theorem segPeriod_eq (hα : α.IsClosedForm) {n : ℕ} (C : ChartChain (torusAtlasR b hb d) n)
    (k : Fin (n + 1)) :
    ∫ t in (0 : ℝ)..1, α.coeff (C.index k) (C.curve k t) (deriv (C.curve k) t) =
      prim α (flatR b d (C.index k) (C.curve k 1)) - prim α (flatR b d (C.index k) (C.curve k 0)) := by
  set i := C.index k
  set c := C.curve k
  have hc1 : ContDiff ℝ 1 c := C.smooth k
  have hcd : Differentiable ℝ c := hc1.differentiable one_ne_zero
  have hF : ∀ t, HasDerivAt (fun s => flatR b d i (c s)) (scaleR b d i * deriv c t) t := by
    intro t
    have := ((hcd t).hasDerivAt.const_mul (scaleR b d i)).const_add (shiftR b d i)
    simpa [flatR] using this
  have hG : ∀ t, HasDerivAt (fun s => prim α (flatR b d i (c s)))
      (beta α (flatR b d i (c t)) (scaleR b d i * deriv c t)) t := fun t =>
    (hasFDerivAt_prim α hα _).comp_hasDerivAt t (hF t)
  have hcont : Continuous (fun t => beta α (flatR b d i (c t)) (scaleR b d i * deriv c t)) :=
    ((contDiff_beta α).continuous.comp ((continuous_flatR b d i).comp hc1.continuous)).clm_apply
      (continuous_const.mul (hc1.continuous_deriv le_rfl))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (hcont.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hs := scaleR_ne_zero b hb d i
  rw [beta_flatR α i (C.mem k ht)]
  unfold liftCoeff
  rw [ContinuousLinearMap.comp_apply, scl_apply]
  congr 1
  field_simp

/-- The chain period of `α` is a sum of differences of `prim α`. -/
theorem chainPeriod_eq (hα : α.IsClosedForm) {n : ℕ} (C : ChartChain (torusAtlasR b hb d) n) :
    α.chainPeriod C = ∑ k, (prim α (flatR b d (C.index k) (C.curve k 1)) -
      prim α (flatR b d (C.index k) (C.curve k 0))) :=
  Finset.sum_congr rfl fun k _ => segPeriod_eq α hα C k

/-! ### The marking loops -/

variable (b hb d) in
/-- **The loops of the compatible torus marking**: `inl ()` the A-loop on `Im W = b/8`,
`inr ()` the B-loop on `Re W = 1/4`. -/
def towerTorusLoops : Unit ⊕ Unit → ChartLoop (torusAtlasR b hb d) :=
  Sum.elim (fun i => ((towerTorusMarkingQ b hb d).a i).toChartLoop)
    (fun i => ((towerTorusMarkingQ b hb d).b i).toChartLoop)

/-- The base point `W₀ = 1/4 + i b/8` of both marking loops. -/
def W₀ (b : ℝ) : ℂ := ((1 / 4 : ℝ) : ℂ) + ((b / 8 : ℝ) : ℂ) * I

theorem chainPeriod_a (hα : α.IsClosedForm) :
    α.chainPeriod ((towerTorusMarkingQ b hb d).a ()).chain = prim α (W₀ b + 1) - prim α (W₀ b) := by
  rw [← toBaseChain_aChainQ (oldSpec b hb d)]
  refine (?_ : α.chainPeriod (FibreMarking.toBaseChain (torusAtlasR b hb d)
    (oldSpec b hb d).B.exterior (oldSpec b hb d).B.exterior_nonempty (aChainQ (oldSpec b hb d))) = _)
  rw [chainPeriod_eq α hα, Fin.sum_univ_two]
  change (prim α (flatR b d (.inl (.inl (aIdxQ 0))) (seg (aWQ b 0) (aDQ 0) 1)) -
      prim α (flatR b d (.inl (.inl (aIdxQ 0))) (seg (aWQ b 0) (aDQ 0) 0))) +
    (prim α (flatR b d (.inl (.inl (aIdxQ 1))) (seg (aWQ b 1) (aDQ 1) 1)) -
      prim α (flatR b d (.inl (.inl (aIdxQ 1))) (seg (aWQ b 1) (aDQ 1) 0))) = _
  simp only [flatR_flat]
  have e1 : seg (aWQ b 0) (aDQ 0) 1 = seg (aWQ b 1) (aDQ 1) 0 := by
    simp only [seg, aWQ, aDQ, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  have e2 : seg (aWQ b 1) (aDQ 1) 1 = W₀ b + 1 := by
    simp only [seg, aWQ, aDQ, W₀, Matrix.cons_val_one]
    push_cast; ring
  have e3 : seg (aWQ b 0) (aDQ 0) 0 = W₀ b := by
    simp only [seg, aWQ, W₀, Matrix.cons_val_zero]
    push_cast; ring
  rw [e1, e2, e3]
  ring

theorem chainPeriod_b (hα : α.IsClosedForm) :
    α.chainPeriod ((towerTorusMarkingQ b hb d).b ()).chain =
      prim α (W₀ b + (b : ℂ) * I) - prim α (W₀ b) := by
  rw [← toBaseChain_bChainQ (oldSpec b hb d)]
  refine (?_ : α.chainPeriod (FibreMarking.toBaseChain (torusAtlasR b hb d)
    (oldSpec b hb d).B.exterior (oldSpec b hb d).B.exterior_nonempty (bChainQ (oldSpec b hb d))) = _)
  rw [chainPeriod_eq α hα, Fin.sum_univ_two]
  change (prim α (flatR b d (.inl (.inl (bIdxQ 0))) (seg (bWQ b 0) (bDQ b 0) 1)) -
      prim α (flatR b d (.inl (.inl (bIdxQ 0))) (seg (bWQ b 0) (bDQ b 0) 0))) +
    (prim α (flatR b d (.inl (.inl (bIdxQ 1))) (seg (bWQ b 1) (bDQ b 1) 1)) -
      prim α (flatR b d (.inl (.inl (bIdxQ 1))) (seg (bWQ b 1) (bDQ b 1) 0))) = _
  simp only [flatR_flat]
  have e1 : seg (bWQ b 0) (bDQ b 0) 1 = seg (bWQ b 1) (bDQ b 1) 0 := by
    simp only [seg, bWQ, bDQ, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  have e2 : seg (bWQ b 1) (bDQ b 1) 1 = W₀ b + (b : ℂ) * I := by
    simp only [seg, bWQ, bDQ, W₀, Matrix.cons_val_one]
    push_cast; ring
  have e3 : seg (bWQ b 0) (bDQ b 0) 0 = W₀ b := by
    simp only [seg, bWQ, W₀, Matrix.cons_val_zero]
    push_cast; ring
  rw [e1, e2, e3]
  ring

/-! ### Periodicity and descent -/

theorem prim_add_nat_mul {l : ℂ} (h : ∀ W, prim α (W + l) = prim α W) (n : ℕ) (W : ℂ) :
    prim α (W + n * l) = prim α W := by
  induction n generalizing W with
  | zero => simp
  | succ n ih =>
    rw [show W + ((n + 1 : ℕ) : ℂ) * l = (W + (n : ℂ) * l) + l by push_cast; ring, h, ih]

theorem prim_add_int_mul {l : ℂ} (h : ∀ W, prim α (W + l) = prim α W) (n : ℤ) (W : ℂ) :
    prim α (W + n * l) = prim α W := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact_mod_cast prim_add_nat_mul α h n W
  · rw [← prim_add_nat_mul α h n (W + ((-(n : ℤ) : ℤ) : ℂ) * l)]
    congr 1; push_cast; ring

/-- **Zero marking periods make `prim α` lattice periodic.** -/
theorem prim_add_lat (hα : α.IsClosedForm)
    (h0 : ∀ x, α.chainPeriod (towerTorusLoops b hb d x).chain = 0) {W l : ℂ}
    (hl : l ∈ (lat b hb).lattice) : prim α (W + l) = prim α W := by
  have hΦ := hasFDerivAt_prim α hα
  have hc := (contDiff_beta α).continuous
  have h1 : ∀ W, prim α (W + 1) = prim α W := by
    intro W
    have hconst := primitive_translate_const hΦ (l := 1)
      (fun W => beta_add_lat α ((mem_lat_iff b hb).mpr ⟨1, 0, by simp⟩)) W (W₀ b)
    have hz := h0 (Sum.inl ())
    change α.chainPeriod ((towerTorusMarkingQ b hb d).a ()).chain = 0 at hz
    rw [chainPeriod_a α hα] at hz
    linarith
  have h2 : ∀ W, prim α (W + (b : ℂ) * I) = prim α W := by
    intro W
    have hconst := primitive_translate_const hΦ (l := (b : ℂ) * I)
      (fun W => beta_add_lat α ((mem_lat_iff b hb).mpr ⟨0, 1, by simp⟩)) W (W₀ b)
    have hz := h0 (Sum.inr ())
    change α.chainPeriod ((towerTorusMarkingQ b hb d).b ()).chain = 0 at hz
    rw [chainPeriod_b α hα] at hz
    linarith
  obtain ⟨m, n, rfl⟩ := (mem_lat_iff b hb).mp hl
  rw [← add_assoc, prim_add_int_mul α h2 n, show (m : ℂ) = (m : ℂ) * 1 by ring,
    prim_add_int_mul α h1 m]

/-- **The descended primitive** on the torus. -/
def descPrim (P : FlatTorus) : ℝ :=
  prim α (flatR b d (cidx b hb d P) (chartR b hb d (cidx b hb d P) P))

theorem descPrim_proj (hα : α.IsClosedForm)
    (h0 : ∀ x, α.chainPeriod (towerTorusLoops b hb d x).chain = 0) (W : ℂ) :
    descPrim α (proj b hb W) = prim α W := by
  unfold descPrim
  set i := cidx b hb d (proj b hb W)
  have hP := proj_flatR_chart b hb d i (cidx_spec (b := b) (hb := hb) (d := d) (proj b hb W))
  have hl := (proj_eq_proj_iff b hb).mp hP.symm
  have := prim_add_lat α hα h0 (W := W) hl
  rwa [add_sub_cancel] at this

variable (b hb d) in
/-- **(S1) on the flat torus**: a closed `C^∞` real form on `torusAtlasR b hb d` whose periods on
the two loops of the compatible marking `towerTorusMarkingQ b hb d` vanish is exact. -/
theorem smoothExactRel_torus : SmoothExactRel (torusAtlasR b hb d) (towerTorusLoops b hb d) := by
  intro α hα h0
  refine ⟨descPrim α, fun i z hz => ?_⟩
  have hfun : (descPrim α ∘ ((torusAtlasR b hb d).chart i).symm) =
      fun z => prim α (flatR b d i z) := by
    funext z
    change descPrim α ((chartR b hb d i).symm z) = _
    rw [chartR_symm, descPrim_proj α hα h0]
  rw [hfun]
  have hA : HasFDerivAt (fun z => flatR b d i z) ((scaleR b d i) • (1 : ℂ →L[ℝ] ℂ)) z := by
    have := (((scaleR b d i) • (1 : ℂ →L[ℝ] ℂ)).hasFDerivAt (x := z)).const_add (shiftR b d i)
    convert this using 1
  have h := (hasFDerivAt_prim α hα (flatR b d i z)).comp z hA
  convert h using 1
  rw [beta_flatR α i hz]
  ext v
  have hs := scaleR_ne_zero b hb d i
  unfold liftCoeff
  simp only [ContinuousLinearMap.comp_apply, scl_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  change α.coeff i z v = α.coeff i z _
  congr 1
  field_simp

end ArithCoh.Jorgenson.Degeneration.TowerFay3
