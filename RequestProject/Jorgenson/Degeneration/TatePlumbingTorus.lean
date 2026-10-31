module

public import RequestProject.Jorgenson.Degeneration.TatePlumbingBase
public import RequestProject.Jorgenson.Surface.PaperJTorus

/-!
# The one-node plumbing of P¹ is the Tate curve `ℂ*/q^ℤ ≅ ℂ/(ℤ + τ′ℤ)`

Base `tateBase` (marked coordinates `z₁ = 2z` at `0`, `z₂ = 2/z` at `∞`), parameter τ.

**Conventions.**
* multiplicative period `q = τ/4` (`tateQ`); `|q| < 1/64`;
* `τ′ = (Log τ − log 4)/(2πi)` with the principal `Complex.log` (`tatePeriod`), so
  `exp(2πi τ′) = q`; `τ′ = a + ib` with `a = arg τ/(2π) ∈ (−1/2, 1/2]` (`tateA`) and
  `b = (log 4 − log|τ|)/(2π) > 0` (`tateB`);
* target `FlatTorus = UnitAddCircle²` with `z = x + τ′y` (`Torus.coordHomeo (tateA τ) (tateB τ)`),
  i.e. exactly the `Surface/PaperJTorus` model `torusAtlas (tateA τ) (tateB τ) (tateB_pos τ)`.
* `torusProj τ : ℂ → FlatTorus` is the quotient map (`= (torusChart k).symm` for every k);
  `tateE τ u = torusProj τ (Log u/(2πi))` is the induced map `ℂ* → ℂ*/q^ℤ ≅ FlatTorus`;
  `tateE_of_exp`: `tateE τ (exp (2πi w)) = torusProj τ w` for every `w`.

**The map.** On the exterior (affine coordinate `x`, `1/8 < |x| < 8`) `Φ = tateE(2x)`; on the
neck (coordinate `z₁`) `Φ = tateE(z₁)`. The two branches `x = z₁/2`, `x = 2z₁/τ` give
`2x = z₁` and `2x = z₁ q⁻¹`, so Φ is well defined (`tateMap`). It is a continuous bijection from
the compact fiber onto the Hausdorff torus, hence a homeomorphism (`tateHomeomorph`).
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold Real

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus

/-! ### The period -/

/-- The multiplicative period `q = τ/4`. -/
def tateQ (τ : Parameter) : ℂ := τ.value / 4

/-- `τ′ = (Log τ − log 4)/(2πi)`, principal branch. -/
def tatePeriod (τ : Parameter) : ℂ := (Complex.log τ.value - (Real.log 4 : ℂ)) / (2 * π * Complex.I)

/-- `Re τ′ = arg τ/(2π)`. -/
def tateA (τ : Parameter) : ℝ := Complex.arg τ.value / (2 * π)

/-- `Im τ′ = (log 4 − log|τ|)/(2π)`. -/
def tateB (τ : Parameter) : ℝ := (Real.log 4 - Real.log ‖τ.value‖) / (2 * π)

theorem tateQ_ne_zero (τ : Parameter) : tateQ τ ≠ 0 := div_ne_zero τ.nonzero (by norm_num)

theorem norm_tateQ (τ : Parameter) : ‖tateQ τ‖ = ‖τ.value‖ / 4 := by
  rw [tateQ, norm_div]
  norm_num

theorem norm_tateQ_pos (τ : Parameter) : 0 < ‖tateQ τ‖ := norm_pos_iff.mpr (tateQ_ne_zero τ)

theorem norm_tateQ_lt (τ : Parameter) : ‖tateQ τ‖ < 1 / 64 := by
  rw [norm_tateQ]
  linarith [τ.small]

theorem tateB_pos (τ : Parameter) : 0 < tateB τ := by
  have h1 : Real.log ‖τ.value‖ < Real.log 4 :=
    Real.log_lt_log (norm_pos_iff.mpr τ.nonzero) (by linarith [τ.small])
  exact div_pos (by linarith) (by positivity)

theorem two_pi_I_ne_zero : (2 * π * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

theorem tatePeriod_eq (τ : Parameter) :
    tatePeriod τ = (tateA τ : ℂ) + (tateB τ : ℂ) * Complex.I := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlog : Complex.log τ.value = (Real.log ‖τ.value‖ : ℂ) + (Complex.arg τ.value : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  rw [tatePeriod, tateA, tateB, hlog, div_eq_iff two_pi_I_ne_zero]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem two_pi_I_mul_tatePeriod (τ : Parameter) :
    2 * π * Complex.I * tatePeriod τ = Complex.log τ.value - (Real.log 4 : ℂ) := by
  rw [tatePeriod, mul_div_cancel₀ _ two_pi_I_ne_zero]

theorem exp_tatePeriod (τ : Parameter) :
    Complex.exp (2 * π * Complex.I * tatePeriod τ) = tateQ τ := by
  rw [two_pi_I_mul_tatePeriod, Complex.exp_sub, Complex.exp_log τ.nonzero, ← Complex.ofReal_exp,
    Real.exp_log (by norm_num), tateQ]
  norm_num

/-! ### The flat torus with period τ′ -/

/-- `(x, y) ↦ x + τ′y`. -/
abbrev tateCoord (τ : Parameter) : ℝ × ℝ ≃ₜ ℂ := coordHomeo (tateA τ) (tateB τ) (tateB_pos τ)

theorem tateCoord_int (τ : Parameter) (m n : ℤ) :
    tateCoord τ ((m : ℝ), (n : ℝ)) = (m : ℂ) + (n : ℂ) * tatePeriod τ := by
  rw [coordHomeo_apply, tatePeriod_eq]
  push_cast
  ring

/-- The quotient map `ℂ → ℂ/(ℤ + τ′ℤ) = FlatTorus`. -/
def torusProj (τ : Parameter) (w : ℂ) : FlatTorus :=
  ((((tateCoord τ).symm w).1 : UnitAddCircle), (((tateCoord τ).symm w).2 : UnitAddCircle))

theorem torusChart_symm_eq (τ : Parameter) (k : Bool × Bool) (w : ℂ) :
    (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).symm w = torusProj τ w := rfl

theorem torusProj_continuous (τ : Parameter) : Continuous (torusProj τ) :=
  ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_fst.comp (tateCoord τ).symm.continuous)).prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_snd.comp (tateCoord τ).symm.continuous))

theorem coe_add_int (x : ℝ) (m : ℤ) : (((x + m : ℝ)) : UnitAddCircle) = (x : UnitAddCircle) := by
  have h0 : (((m : ℝ)) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
  rw [AddCircle.coe_add, h0, add_zero]

theorem tateCoord_symm_add (τ : Parameter) (w : ℂ) (m n : ℤ) :
    (tateCoord τ).symm (w + tateCoord τ ((m : ℝ), (n : ℝ))) =
      (tateCoord τ).symm w + ((m : ℝ), (n : ℝ)) := by
  apply (tateCoord τ).injective
  rw [Homeomorph.apply_symm_apply, coordHomeo_add, Homeomorph.apply_symm_apply]

theorem torusProj_add_lattice (τ : Parameter) (w : ℂ) (m n : ℤ) :
    torusProj τ (w + tateCoord τ ((m : ℝ), (n : ℝ))) = torusProj τ w := by
  unfold torusProj
  rw [tateCoord_symm_add]
  simp only [Prod.fst_add, Prod.snd_add, coe_add_int]

theorem torusProj_add_int (τ : Parameter) (w : ℂ) (m : ℤ) :
    torusProj τ (w + m) = torusProj τ w := by
  have h := torusProj_add_lattice τ w m 0
  rwa [tateCoord_int, Int.cast_zero, zero_mul, add_zero] at h

theorem torusProj_add_period (τ : Parameter) (w : ℂ) :
    torusProj τ (w + tatePeriod τ) = torusProj τ w := by
  have h := torusProj_add_lattice τ w 0 1
  rwa [tateCoord_int, Int.cast_zero, Int.cast_one, zero_add, one_mul] at h

theorem torusProj_eq_iff (τ : Parameter) {w w' : ℂ} (h : torusProj τ w = torusProj τ w') :
    ∃ m n : ℤ, w' = w + tateCoord τ ((m : ℝ), (n : ℝ)) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  obtain ⟨m, hm⟩ := exists_int_of_coe_eq h1
  obtain ⟨n, hn⟩ := exists_int_of_coe_eq h2
  refine ⟨m, n, ?_⟩
  apply (tateCoord τ).symm.injective
  rw [tateCoord_symm_add]
  exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)

theorem torusProj_surjective (τ : Parameter) : Function.Surjective (torusProj τ) := by
  rintro ⟨P1, P2⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective P1
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective P2
  refine ⟨tateCoord τ (s, t), ?_⟩
  simp only [torusProj, Homeomorph.symm_apply_apply]

/-! ### The exponential and the map `ℂ* → FlatTorus` -/

/-- `w ↦ exp(2πi w)`. -/
def ex (w : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * w)

theorem ex_add (w w' : ℂ) : ex (w + w') = ex w * ex w' := by
  rw [ex, ex, ex, mul_add, Complex.exp_add]

theorem ex_lattice (τ : Parameter) (m n : ℤ) :
    ex (tateCoord τ ((m : ℝ), (n : ℝ))) = tateQ τ ^ n := by
  rw [tateCoord_int, ex, mul_add, Complex.exp_add,
    show 2 * π * Complex.I * (m : ℂ) = (m : ℂ) * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul,
    show 2 * π * Complex.I * ((n : ℂ) * tatePeriod τ) = (n : ℂ) * (2 * π * Complex.I * tatePeriod τ) by
      ring, Complex.exp_int_mul, exp_tatePeriod]

theorem ex_log_div (u : ℂ) (hu : u ≠ 0) : ex (Complex.log u / (2 * π * Complex.I)) = u := by
  rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, Complex.exp_log hu]

/-- The induced map `ℂ* → ℂ*/q^ℤ ≅ FlatTorus`. -/
def tateE (τ : Parameter) (u : ℂ) : FlatTorus := torusProj τ (Complex.log u / (2 * π * Complex.I))

theorem tateE_of_exp (τ : Parameter) (w : ℂ) : tateE τ (ex w) = torusProj τ w := by
  have hu : ex w ≠ 0 := Complex.exp_ne_zero _
  have h := ex_log_div (ex w) hu
  unfold ex at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hw : Complex.log (ex w) / (2 * π * Complex.I) = w + (n : ℂ) := by
    apply mul_left_cancel₀ two_pi_I_ne_zero
    unfold ex
    rw [hn]
    ring
  rw [tateE, hw, torusProj_add_int]

theorem tateE_eq_of_ex {τ : Parameter} {w u : ℂ} (h : ex w = u) : tateE τ u = torusProj τ w := by
  rw [← h, tateE_of_exp]

theorem tateE_mul_zpow (τ : Parameter) {u : ℂ} (hu : u ≠ 0) (n : ℤ) :
    tateE τ (u * tateQ τ ^ n) = tateE τ u := by
  have h : ex (Complex.log u / (2 * π * Complex.I) + tateCoord τ ((0 : ℤ), (n : ℝ))) =
      u * tateQ τ ^ n := by
    rw [ex_add, ex_log_div u hu, show ((n : ℝ)) = ((n : ℤ) : ℝ) from rfl, ex_lattice]
  rw [tateE_eq_of_ex h, torusProj_add_lattice]
  rfl

theorem tateE_eq_iff {τ : Parameter} {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : tateE τ u = tateE τ v) : ∃ n : ℤ, v = u * tateQ τ ^ n := by
  obtain ⟨m, n, hmn⟩ := torusProj_eq_iff τ h
  refine ⟨n, ?_⟩
  have := congrArg ex hmn
  rwa [ex_log_div v hv, ex_add, ex_log_div u hu, ex_lattice] at this

theorem tateE_surjective (τ : Parameter) : ∀ P : FlatTorus, ∃ u : ℂ, u ≠ 0 ∧ tateE τ u = P := by
  intro P
  obtain ⟨w, rfl⟩ := torusProj_surjective τ P
  exact ⟨ex w, Complex.exp_ne_zero _, tateE_of_exp τ w⟩

/-- Local form: `tateE u = torusProj (Log z/(2πi) + Log(u/z)/(2πi))` for all `u ≠ 0`. -/
theorem tateE_local (τ : Parameter) {z u : ℂ} (hz : z ≠ 0) (hu : u ≠ 0) :
    tateE τ u = torusProj τ (Complex.log z / (2 * π * Complex.I) +
      Complex.log (u / z) / (2 * π * Complex.I)) := by
  apply tateE_eq_of_ex
  rw [ex_add, ex_log_div z hz, ex_log_div _ (div_ne_zero hu hz)]
  field_simp

/-- The local logarithm `u ↦ Log z/(2πi) + Log(u/z)/(2πi)`. -/
def localLift (z u : ℂ) : ℂ :=
  Complex.log z / (2 * π * Complex.I) + Complex.log (u / z) / (2 * π * Complex.I)

theorem localLift_self {z : ℂ} (hz : z ≠ 0) :
    localLift z z = Complex.log z / (2 * π * Complex.I) := by
  simp [localLift, div_self hz]

theorem localLift_continuousAt {z : ℂ} (hz : z ≠ 0) : ContinuousAt (localLift z) z := by
  have h1 : ContinuousAt (fun u : ℂ => u / z) z := continuousAt_id.div_const z
  have h2 : ContinuousAt Complex.log (z / z) := by
    apply continuousAt_clog
    rw [div_self hz]
    exact Complex.one_mem_slitPlane
  exact continuousAt_const.add ((h2.comp (f := fun u : ℂ => u / z) h1).div_const _)

theorem tateE_continuousAt (τ : Parameter) {z : ℂ} (hz : z ≠ 0) : ContinuousAt (tateE τ) z := by
  have h : (torusProj τ ∘ localLift z) =ᶠ[𝓝 z] tateE τ := by
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu
    exact (tateE_local τ hz hu).symm
  exact ((torusProj_continuous τ).continuousAt.comp (localLift_continuousAt hz)).congr h

/-! ### The map on the plumbing fiber -/

/-- The `ℂ*`-coordinate of a point of either piece: `2x` on the exterior, `z₁` on the neck. -/
def tateLift (τ : Parameter) : tateBase.exterior ⊕ τ.neck → ℂ
  | .inl x => 2 * extCoord x
  | .inr z => (z : ℂ)

theorem tateLift_ne_zero (τ : Parameter) (s : tateBase.exterior ⊕ τ.neck) : tateLift τ s ≠ 0 := by
  cases s with
  | inl x => exact mul_ne_zero two_ne_zero (extCoord_ne_zero x)
  | inr z => exact neck_ne_zero τ z

theorem tateLift_continuous (τ : Parameter) : Continuous (tateLift τ) :=
  continuous_sum_dom.mpr ⟨continuous_const.mul extCoord_continuous, continuous_subtype_val⟩

/-- The overlap identifications in coordinates: `2x = z₁` or `2x = z₁ q⁻¹`. -/
theorem overlap_coord (τ : Parameter) (x : tateBase.exterior) (z : τ.neck)
    (h : x ∈ (overlap tateBase τ).source ∧ overlap tateBase τ x = z) :
    2 * extCoord x = z ∨ 2 * extCoord x = (z : ℂ) * tateQ τ ^ (-1 : ℤ) := by
  have hz := neck_ne_zero τ z
  rcases (overlap_graph tateBase τ x z).mp h with h1 | h2
  · left
    rw [tateBase_first_symm] at h1
    rw [extCoord, h1, chartN_coe]
    ring
  · right
    rw [tateBase_second_symm_ne (div_ne_zero τ.nonzero hz)] at h2
    rw [extCoord, h2, chartN_coe, tateQ, zpow_neg_one]
    field_simp [τ.nonzero, hz]
    ring

theorem tateLift_respects (τ : Parameter) (a b : tateBase.exterior ⊕ τ.neck)
    (h : OpenGluing.Rel (overlap tateBase τ) a b) : tateE τ (tateLift τ a) = tateE τ (tateLift τ b) := by
  have key : ∀ (x : tateBase.exterior) (z : τ.neck),
      x ∈ (overlap tateBase τ).source ∧ overlap tateBase τ x = z →
        tateE τ (2 * extCoord x) = tateE τ z := by
    intro x z hxz
    rcases overlap_coord τ x z hxz with h1 | h2
    · rw [h1]
    · rw [h2, tateE_mul_zpow τ (neck_ne_zero τ z)]
  cases a with
  | inl x =>
    cases b with
    | inl x' =>
      change x = x' at h
      subst h
      rfl
    | inr z => exact key x z h
  | inr z =>
    cases b with
    | inl x => exact (key x z h).symm
    | inr z' =>
      change z = z' at h
      subst h
      rfl

/-- The Tate uniformization map on the actual plumbing fiber. -/
def tateMap (τ : Parameter) : Fiber tateBase τ → FlatTorus :=
  Quotient.lift (fun s => tateE τ (tateLift τ s)) (fun a b h => tateLift_respects τ a b h)

theorem tateMap_exterior (τ : Parameter) (x : tateBase.exterior) :
    tateMap τ (exteriorInclusion tateBase τ x) = tateE τ (2 * extCoord x) := rfl

theorem tateMap_neck (τ : Parameter) (z : τ.neck) :
    tateMap τ (neckInclusion tateBase τ z) = tateE τ z := rfl

theorem tateMap_continuous (τ : Parameter) : Continuous (tateMap τ) := by
  apply Continuous.quotient_lift
  rw [continuous_iff_continuousAt]
  intro s
  exact (tateE_continuousAt τ (tateLift_ne_zero τ s)).comp (tateLift_continuous τ).continuousAt

/-! ### Bijectivity -/

theorem exterior_lift_bounds (x : tateBase.exterior) :
    1 / 4 < ‖2 * extCoord x‖ ∧ ‖2 * extCoord x‖ < 16 := by
  obtain ⟨h1, h2⟩ := extCoord_bounds x
  rw [norm_mul]
  norm_num
  constructor <;> linarith

/-- An integer exponent relating two points of an annulus `(α, β)` with `βρ ≤ α` is zero. -/
theorem zpow_ratio_eq_zero {ρ α β s t : ℝ} {n : ℤ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα : 0 < α)
    (hs : α < s ∧ s < β) (ht : α < t ∧ t < β) (h : t = s * ρ ^ n) (hαβ : β * ρ ≤ α) : n = 0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · have hle : ρ ^ (-n) ≤ ρ ^ (1 : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ hρ0 hρ1.le (by omega)
    rw [zpow_one] at hle
    have hs' : s = t * ρ ^ (-n) := by
      rw [h, mul_assoc, ← zpow_add₀ hρ0.ne', add_neg_cancel, zpow_zero, mul_one]
    have : s ≤ t * ρ := by rw [hs']; exact mul_le_mul_of_nonneg_left hle (by linarith)
    nlinarith
  · have hle : ρ ^ n ≤ ρ ^ (1 : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ hρ0 hρ1.le (by omega)
    rw [zpow_one] at hle
    have : t ≤ s * ρ := by rw [h]; exact mul_le_mul_of_nonneg_left hle (by linarith)
    nlinarith

theorem norm_mul_zpow (u : ℂ) (q : ℂ) (n : ℤ) : ‖u * q ^ n‖ = ‖u‖ * ‖q‖ ^ n := by
  rw [norm_mul, norm_zpow]

/-- Mixed case: an exterior and a neck coordinate related by `q^n` have `n ∈ {0, 1}`. -/
theorem mixed_exponent (τ : Parameter) {u z : ℂ} {n : ℤ} (hu : 1 / 4 < ‖u‖ ∧ ‖u‖ < 16)
    (hz : ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1) (h : z = u * tateQ τ ^ n) : n = 0 ∨ n = 1 := by
  have hρ0 := norm_tateQ_pos τ
  have hρ1 : ‖tateQ τ‖ < 1 := by linarith [norm_tateQ_lt τ]
  have hτ := norm_pos_iff.mpr τ.nonzero
  have hzn : ‖z‖ = ‖u‖ * ‖tateQ τ‖ ^ n := by rw [h, norm_mul_zpow]
  by_contra hn
  push_neg at hn
  rcases lt_or_gt_of_ne hn.1 with hneg | hpos
  · have hle : ‖tateQ τ‖ ^ (-1 : ℤ) ≤ ‖tateQ τ‖ ^ n :=
      zpow_le_zpow_right_of_le_one₀ hρ0 hρ1.le (by omega)
    have h4 : 4 / ‖τ.value‖ = ‖tateQ τ‖ ^ (-1 : ℤ) := by rw [zpow_neg_one, norm_tateQ, inv_div]
    rw [← h4] at hle
    have : ‖u‖ * (4 / ‖τ.value‖) ≤ ‖z‖ := by
      rw [hzn]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    have h1 : 1 < ‖u‖ * (4 / ‖τ.value‖) := by
      rw [mul_div_assoc', lt_div_iff₀ hτ]
      linarith [τ.small]
    linarith [hz.2]
  · have hle : ‖tateQ τ‖ ^ n ≤ ‖tateQ τ‖ ^ (2 : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ hρ0 hρ1.le (by omega)
    have h2 : ‖tateQ τ‖ ^ (2 : ℤ) = (‖τ.value‖ / 4) ^ 2 := by rw [norm_tateQ]; norm_cast
    rw [h2] at hle
    have : ‖z‖ ≤ ‖u‖ * (‖τ.value‖ / 4) ^ 2 := by
      rw [hzn]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    have h3 : ‖u‖ * (‖τ.value‖ / 4) ^ 2 < ‖τ.value‖ := by
      have : ‖u‖ * (‖τ.value‖ / 4) ^ 2 < 16 * (‖τ.value‖ / 4) ^ 2 :=
        mul_lt_mul_of_pos_right hu.2 (by positivity)
      nlinarith [τ.small]
    linarith [hz.1]

theorem exterior_glue_of_eq (τ : Parameter) (x : tateBase.exterior) (z : τ.neck)
    (h : (z : ℂ) = 2 * extCoord x) :
    exteriorInclusion tateBase τ x = neckInclusion tateBase τ z := by
  apply (OpenGluing.left_eq_right _ x z).mpr
  apply (overlap_graph tateBase τ x z).mpr
  left
  rw [tateBase_first_symm, h, ← coe_extCoord x]
  congr 1
  ring

theorem exterior_glue_of_eq_q (τ : Parameter) (x : tateBase.exterior) (z : τ.neck)
    (h : (z : ℂ) = 2 * extCoord x * tateQ τ) :
    exteriorInclusion tateBase τ x = neckInclusion tateBase τ z := by
  have hz := neck_ne_zero τ z
  apply (OpenGluing.left_eq_right _ x z).mpr
  apply (overlap_graph tateBase τ x z).mpr
  right
  rw [tateBase_second_symm_ne (div_ne_zero τ.nonzero hz), h, ← coe_extCoord x]
  congr 1
  have hx := extCoord_ne_zero x
  rw [tateQ]
  field_simp [τ.nonzero, hx]
  norm_num

theorem tateMap_injective (τ : Parameter) : Function.Injective (tateMap τ) := by
  have hρ0 := norm_tateQ_pos τ
  have hρ1 : ‖tateQ τ‖ < 1 := by linarith [norm_tateQ_lt τ]
  have hτ := norm_pos_iff.mpr τ.nonzero
  -- the mixed case, in one direction
  have mixed : ∀ (x : tateBase.exterior) (z : τ.neck),
      tateE τ (2 * extCoord x) = tateE τ z →
        exteriorInclusion tateBase τ x = neckInclusion tateBase τ z := by
    intro x z hE
    obtain ⟨n, hn⟩ := tateE_eq_iff (mul_ne_zero two_ne_zero (extCoord_ne_zero x))
      (neck_ne_zero τ z) hE
    rcases mixed_exponent τ (exterior_lift_bounds x) ⟨z.2.1, z.2.2⟩ hn with h0 | h1
    · subst h0
      rw [zpow_zero, mul_one] at hn
      exact exterior_glue_of_eq τ x z hn
    · subst h1
      rw [zpow_one] at hn
      exact exterior_glue_of_eq_q τ x z hn
  intro p p' hpp'
  rcases fiber_cover tateBase τ p with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · rcases fiber_cover tateBase τ p' with ⟨x', rfl⟩ | ⟨z', rfl⟩
    · rw [tateMap_exterior, tateMap_exterior] at hpp'
      obtain ⟨n, hn⟩ := tateE_eq_iff (mul_ne_zero two_ne_zero (extCoord_ne_zero x))
        (mul_ne_zero two_ne_zero (extCoord_ne_zero x')) hpp'
      have hn0 : n = 0 := by
        refine zpow_ratio_eq_zero hρ0 hρ1 (by norm_num : (0 : ℝ) < 1 / 4)
          (exterior_lift_bounds x) (exterior_lift_bounds x') (by rw [hn, norm_mul_zpow]) ?_
        rw [norm_tateQ]
        linarith [τ.small]
      rw [hn0, zpow_zero, mul_one] at hn
      have : extCoord x = extCoord x' := by linear_combination -hn / 2
      rw [extCoord_injective this]
    · exact mixed x z' hpp'
  · rcases fiber_cover tateBase τ p' with ⟨x', rfl⟩ | ⟨z', rfl⟩
    · exact (mixed x' z hpp'.symm).symm
    · rw [tateMap_neck, tateMap_neck] at hpp'
      obtain ⟨n, hn⟩ := tateE_eq_iff (neck_ne_zero τ z) (neck_ne_zero τ z') hpp'
      have hn0 : n = 0 := by
        refine zpow_ratio_eq_zero hρ0 hρ1 hτ ⟨z.2.1, z.2.2⟩ ⟨z'.2.1, z'.2.2⟩
          (by rw [hn, norm_mul_zpow]) ?_
        rw [norm_tateQ]
        linarith
      rw [hn0, zpow_zero, mul_one] at hn
      rw [Subtype.ext hn.symm]

theorem tateMap_surjective (τ : Parameter) : Function.Surjective (tateMap τ) := by
  intro P
  obtain ⟨ζ, hζ, rfl⟩ := tateE_surjective τ P
  have hρ0 := norm_tateQ_pos τ
  have hρ1 : ‖tateQ τ‖ < 1 := by linarith [norm_tateQ_lt τ]
  have hτ := norm_pos_iff.mpr τ.nonzero
  have hy : 1 < ‖tateQ τ‖⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow
    (div_pos (norm_pos_iff.mpr hζ) (by positivity : (0 : ℝ) < 2 * ‖τ.value‖)) hy
  set ζ' := ζ * tateQ τ ^ k with hζ'
  have hpow : 0 < (‖tateQ τ‖⁻¹) ^ k := zpow_pos (by positivity) k
  have hnorm : ‖ζ'‖ = ‖ζ‖ / (‖tateQ τ‖⁻¹) ^ k := by
    rw [hζ', norm_mul_zpow, inv_zpow, div_inv_eq_mul]
  have hlo : 2 * ‖τ.value‖ ≤ ‖ζ'‖ := by
    rw [hnorm, le_div_iff₀ hpow]
    rw [le_div_iff₀ (by positivity)] at hk1
    linarith
  have hhi : ‖ζ'‖ < 8 := by
    have hy8 : ‖tateQ τ‖⁻¹ * (2 * ‖τ.value‖) = 8 := by
      rw [norm_tateQ, inv_div]
      field_simp
      ring
    rw [hnorm, div_lt_iff₀ hpow]
    rw [div_lt_iff₀ (by positivity), zpow_add₀ (by positivity), zpow_one, mul_assoc, hy8] at hk2
    linarith
  have hE : tateE τ ζ' = tateE τ ζ := tateE_mul_zpow τ hζ k
  by_cases h1 : ‖ζ'‖ < 1
  · refine ⟨neckInclusion tateBase τ ⟨ζ', ?_, h1⟩, ?_⟩
    · linarith
    · rw [tateMap_neck]
      exact hE
  · push_neg at h1
    have hmem : ((ζ' / 2 : ℂ) : ProjLine) ∈ (tateBase.exterior : Set ProjLine) := by
      rw [coe_mem_tateExterior_iff, norm_div]
      norm_num
      constructor <;> linarith
    refine ⟨exteriorInclusion tateBase τ ⟨_, hmem⟩, ?_⟩
    rw [tateMap_exterior]
    have : extCoord ⟨_, hmem⟩ = ζ' / 2 := chartN_coe _
    rw [this, mul_div_cancel₀ _ two_ne_zero]
    exact hE

theorem tateMap_bijective (τ : Parameter) : Function.Bijective (tateMap τ) :=
  ⟨tateMap_injective τ, tateMap_surjective τ⟩

/-- **The plumbing fiber of P¹ at τ is homeomorphic to the flat torus `ℂ/(ℤ + τ′ℤ)`**, with
`τ′ = (Log τ − log 4)/(2πi)`. -/
def tateHomeomorph (τ : Parameter) : Fiber tateBase τ ≃ₜ FlatTorus :=
  (tateMap_continuous τ).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (tateMap_bijective τ))

theorem tateHomeomorph_apply (τ : Parameter) (p : Fiber tateBase τ) :
    tateHomeomorph τ p = tateMap τ p := rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
