module

public import RequestProject.Jorgenson.Degeneration.TatePlumbingTorus
public import RequestProject.Jorgenson.Degeneration.PlumbingCrossingCycle

/-!
# Codex's marking cycles under the Tate homeomorphism

* **A-cycle.** `tateMap_coreCurve`: Codex's core circle `coreCurve tateBase τ t`
  (`|z₁| = √|τ|`, once around) maps to `torusProj τ (c₀ + t)` with
  `c₀ = log √|τ| /(2πi)`; equivalently (`tateMap_coreCurve_coords`) to the loop
  `t ↦ (x₀ + t, y₀)` in `UnitAddCircle²`, i.e. the first standard generator, with lift
  displacement `1`.
* **B-cycle.** For `1/4 < r < 1`, `tateCrossingLoop τ r` is the closed loop
  "exterior real segment from Codex's second cut point (`z₂ = r`, i.e. `z = 2/r`) to the first
  cut point (`z₁ = r`, i.e. `z = r/2`), followed by Codex's `neckCrossingPath`" — the shape of
  Codex's `crossingCyclePath`, with the explicit radial exterior arc. `tateCrossingLoop_lift`:
  it has a continuous lift to `ℂ` through `torusProj τ` with displacement exactly
  `τ′ = tatePeriod τ`. Hence `B ↦ τ′` (the second standard generator) in the lattice
  `ℤ + τ′ℤ = π₁(FlatTorus)`.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped Real

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Degeneration.Cylinder

/-! ### The A-cycle -/

/-- The base point of the lifted core circle. -/
def coreLiftBase (τ : Parameter) : ℂ := (Real.log τ.coreRadius : ℂ) / (2 * π * Complex.I)

theorem tateMap_coreCurve (τ : Parameter) (t : ℝ) :
    tateMap τ (coreCurve tateBase τ t) = torusProj τ (coreLiftBase τ + t) := by
  change tateE τ (corePoint τ t) = _
  apply tateE_eq_of_ex
  rw [ex_add, coreLiftBase]
  unfold ex
  rw [mul_div_cancel₀ _ two_pi_I_ne_zero, ← Complex.ofReal_exp,
    Real.exp_log τ.coreRadius_pos, corePoint, angularMode, frequency]
  congr 1
  push_cast
  ring_nf

theorem tateCoord_real (τ : Parameter) (t : ℝ) : tateCoord τ (t, 0) = (t : ℂ) := by
  rw [coordHomeo_apply]
  simp

/-- The core circle is the first standard loop `t ↦ (x₀ + t, y₀)` of `UnitAddCircle²`. -/
theorem tateMap_coreCurve_coords (τ : Parameter) (t : ℝ) :
    tateMap τ (coreCurve tateBase τ t) =
      (((((tateCoord τ).symm (coreLiftBase τ)).1 + t : ℝ) : UnitAddCircle),
        ((((tateCoord τ).symm (coreLiftBase τ)).2 : ℝ) : UnitAddCircle)) := by
  rw [tateMap_coreCurve]
  have h : (tateCoord τ).symm (coreLiftBase τ + t) = (tateCoord τ).symm (coreLiftBase τ) + (t, 0) := by
    apply (tateCoord τ).injective
    rw [Homeomorph.apply_symm_apply, coordHomeo_add, Homeomorph.apply_symm_apply, tateCoord_real]
  simp only [torusProj, h, Prod.fst_add, Prod.snd_add, add_zero]

/-! ### The B-cycle -/

section Crossing

variable (τ : Parameter) (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)

/-- The radial exterior segment, in the affine coordinate, from `2/r` to `r/2`. -/
def arcCoord (t : ℝ) : ℝ := 2 / r + t * (r / 2 - 2 / r)

include hr hr1 in
theorem arcCoord_bounds {t : ℝ} (ht : t ∈ unitInterval) :
    1 / 8 < arcCoord r t ∧ arcCoord r t < 8 := by
  have hr0 : 0 < r := by linarith
  have h1 : r / 2 < 2 / r := by
    rw [div_lt_div_iff₀ (by norm_num) hr0]
    nlinarith
  have h2 : 1 / 8 < r / 2 := by linarith
  have h3 : 2 / r < 8 := by rw [div_lt_iff₀ hr0]; linarith
  obtain ⟨ht0, ht1⟩ := ht
  unfold arcCoord
  constructor <;> nlinarith

include hr hr1 in
theorem arcCoord_mem {t : ℝ} (ht : t ∈ unitInterval) :
    (((arcCoord r t : ℝ) : ℂ) : ProjLine) ∈ (tateBase.exterior : Set ProjLine) := by
  obtain ⟨h1, h2⟩ := arcCoord_bounds r hr hr1 ht
  rw [coe_mem_tateExterior_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact ⟨h1, h2⟩

theorem arcCoord_continuous : Continuous (arcCoord r) := by
  unfold arcCoord
  fun_prop

theorem secondCutPoint_val :
    ((secondCutPoint tateBase r hr hr1 : tateBase.exterior) : ProjLine) =
      (((2 / r : ℝ) : ℂ) : ProjLine) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by linarith)
  change tateBase.second.symm (r : ℂ) = _
  rw [tateBase_second_symm_ne hr0]
  push_cast
  rfl

theorem firstCutPoint_val :
    ((firstCutPoint tateBase r hr hr1 : tateBase.exterior) : ProjLine) =
      (((r / 2 : ℝ) : ℂ) : ProjLine) := by
  change tateBase.first.symm (r : ℂ) = _
  rw [tateBase_first_symm]
  push_cast
  rfl

/-- The exterior arc from the second cut point to the first. -/
def exteriorArc :
    Path (exteriorInclusion tateBase τ (secondCutPoint tateBase r hr hr1))
      (exteriorInclusion tateBase τ (firstCutPoint tateBase r hr hr1)) where
  toFun t := exteriorInclusion tateBase τ ⟨_, arcCoord_mem r hr hr1 t.2⟩
  continuous_toFun := (exterior_openEmbedding tateBase τ).continuous.comp
    ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
      ((arcCoord_continuous r).comp continuous_subtype_val))).subtype_mk _)
  source' := by
    apply congrArg (exteriorInclusion tateBase τ)
    apply Subtype.ext
    rw [secondCutPoint_val]
    simp [arcCoord]
  target' := by
    apply congrArg (exteriorInclusion tateBase τ)
    apply Subtype.ext
    rw [firstCutPoint_val]
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [arcCoord, h1]
    congr 2
    ring

/-- The closed crossing loop (based at the second cut point). -/
def tateCrossingLoop :
    Path (exteriorInclusion tateBase τ (secondCutPoint tateBase r hr hr1))
      (exteriorInclusion tateBase τ (secondCutPoint tateBase r hr hr1)) :=
  (exteriorArc τ r hr hr1).trans (neckCrossingPath tateBase τ r hr hr1)

/-- Lift of the exterior arc: `t ↦ log(2·arcCoord t)/(2πi)`. -/
def arcLiftFun (t : ℝ) : ℂ := (Real.log (2 * arcCoord r t) : ℂ) / (2 * π * Complex.I)

def arcLift :
    Path ((Real.log (4 / r) : ℂ) / (2 * π * Complex.I)) ((Real.log r : ℂ) / (2 * π * Complex.I)) where
  toFun t := arcLiftFun r t
  continuous_toFun := by
    unfold arcLiftFun
    have hpos : ∀ t : unitInterval, 2 * arcCoord r t ≠ 0 := fun t => by
      linarith [(arcCoord_bounds r hr hr1 t.2).1]
    refine Continuous.div_const (Complex.continuous_ofReal.comp ?_) _
    exact ((continuous_const.mul ((arcCoord_continuous r).comp continuous_subtype_val)).log hpos)
  source' := by
    have hr0 : r ≠ 0 := by linarith
    simp only [arcLiftFun, arcCoord, Set.Icc.coe_zero, zero_mul, add_zero]
    congr 3
    field_simp
    ring
  target' := by
    simp only [arcLiftFun, arcCoord, Set.Icc.coe_one, one_mul]
    congr 3
    ring

/-- Lift of Codex's neck crossing path: `t ↦ crossingExponent τ r t/(2πi)`. -/
def neckLift :
    Path ((Real.log r : ℂ) / (2 * π * Complex.I))
      (crossingExponent τ r 1 / (2 * π * Complex.I)) where
  toFun t := crossingExponent τ r t / (2 * π * Complex.I)
  continuous_toFun := by
    unfold crossingExponent
    fun_prop
  source' := by simp [crossingExponent]
  target' := rfl

/-- The lift of the whole loop. -/
def crossingLift := (arcLift r hr hr1).trans (neckLift τ r)

theorem exteriorArc_lift (s : unitInterval) :
    tateMap τ (exteriorArc τ r hr hr1 s) = torusProj τ (arcLift r hr hr1 s) := by
  change tateE τ (2 * extCoord ⟨_, arcCoord_mem r hr hr1 s.2⟩) = torusProj τ (arcLiftFun r s)
  apply tateE_eq_of_ex
  have hpos : 0 < 2 * arcCoord r s := by linarith [(arcCoord_bounds r hr hr1 s.2).1]
  rw [arcLiftFun, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, ← Complex.ofReal_exp, Real.exp_log hpos]
  simp only [extCoord, chartN_coe]
  push_cast
  rfl

theorem neckCrossingPath_lift (s : unitInterval) :
    tateMap τ (neckCrossingPath tateBase τ r hr hr1 s) = torusProj τ (neckLift τ r s) := by
  change tateE τ (neckCrossing τ r s) = torusProj τ (crossingExponent τ r s / (2 * π * Complex.I))
  apply tateE_eq_of_ex
  rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero]
  rfl

theorem tateCrossingLoop_lift (t : unitInterval) :
    tateMap τ (tateCrossingLoop τ r hr hr1 t) = torusProj τ (crossingLift τ r hr hr1 t) := by
  unfold tateCrossingLoop crossingLift
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · exact exteriorArc_lift τ r hr hr1 _
  · exact neckCrossingPath_lift τ r hr hr1 _

/-- **B ↦ τ′.** The lift of the crossing loop has displacement exactly `τ′`. -/
theorem crossingLift_displacement :
    crossingLift τ r hr hr1 1 - crossingLift τ r hr hr1 0 = tatePeriod τ := by
  have hr0 : 0 < r := by linarith
  rw [(crossingLift τ r hr hr1).target, (crossingLift τ r hr hr1).source, tatePeriod,
    ← sub_div, Real.log_div (by norm_num) hr0.ne']
  congr 1
  simp only [crossingExponent, crossingLog, Complex.ofReal_one, one_mul]
  push_cast
  ring

/-- The lift of the core circle has displacement `1` (the A-period). -/
theorem coreLift_displacement :
    (coreLiftBase τ + ((1 : ℝ) : ℂ)) - (coreLiftBase τ + ((0 : ℝ) : ℂ)) = 1 := by
  push_cast
  ring

end Crossing

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
