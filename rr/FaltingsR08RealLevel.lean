import FaltingsR08RealAeNeZero

/-! # The Corollary to Theorem 3 at real places: the corrected level / volume interface

Faltings 1984, Corollary to Theorem 3 (p. 407). The level interface of the R08 chain
(`FaltingsR08ActualLevel`, `FaltingsR08XSigmaLevel`: `frame : H⁰ ⊗ ℝ → Π_{w ∈ S_∞} ℂ^rk`,
`volume_ge` with `Π_w V(L_w^n)`, and the frame-Jacobian identity `hmap` of `frrR08_volume_ge_of_map`)
is mis-stated at real places: `H⁰ ⊗_ℚ ℝ = (K ⊗ ℝ)^rk` has real dimension `rk [K:ℚ] = rk(r₁ + 2r₂)`,
the target `rk · 2(r₁ + r₂)`, so `hmap` is false as soon as `K` has a real place
(`frrR08_hmap_false_of_isReal`).

## Faithful real-place interface (here)
At a real place `w` (`σ_w = conj σ_w`) the space that `H⁰ ⊗_{K,w} ℝ` maps to is the real form
`L(E_w)^{F_∞}` of `L(E_w) = Γ(X_w, O(nD))`; an `L²(μ_w)`-orthonormal basis `φ` of the real form is
also a `ℂ`-orthonormal basis of `L(E_w)` (the `L²` form is `F_∞`-real), so the real form is `ℝ^rk`
in the coordinates of `φ`. The volume form of the real form is the one of the real line
`det L(E_w)^{F_∞}` with the restricted metric: if the Theorem-1 volume on `L(E_w) = ℂ^rk` is
`vol = s · Leb` (`s = (ν(E) |det b|)²`, `FaltingsT2VolumeData.scale`, the square of the metric of
`det` at the orthonormal basis), the real-form volume is `√s · Leb_{ℝ^rk}` (`realVol`): a basis has
real volume = `‖det‖`, complex volume = `‖det‖²`, the `m_w = 1, 2` of the actual Haar density
`originalPointHaarDensity = Π_w ν_w(ε_w)^{m_w}`.

* `FrrR08RealTarget K r = Π_{w real} ℝ^r × Π_{w complex} ℂ^r`; **`frrR08RealTarget_finrank`**:
  real dimension `r [K:ℚ]`, the dimension of `H⁰ ⊗ ℝ` (**`frrR08_finrank_realTarget_eq`**).
* `faltingsT2RealL2UnitBall`, `FaltingsT2VolumeData.realVol`, `faltingsT2RealVolume`
  (`V_ℝ(L_w) = vol_ℝ{f ∈ L^{F_∞} : ∫ ‖f‖² dμ ≤ 1}`), and **`faltingsT2_sqrt_volume_le_realVolume`**:
  `√V(L_w) ≤ V_ℝ(L_w)` (`Γ(r/2+1)² ≤ r!`, log-convexity of `Γ`).
* `frrR08PlaceVolume w S` = `V_ℝ` at real `w`, `V` at complex `w`.
* **`frrR08_real_volume_ge_of_map`**: the corrected `hmap`
  `map frame (ν-Haar) = κ^rk · (Π_{w real} vol_ℝ,w × Π_{w complex} vol_w)` gives the corrected
  `volume_ge` with `loss = −log κ` (`κ = 2^{r₂}` absorbs the trace normalisation `2^{r₂ rk}` of the
  reference Haar measure).
* **`frrR08_exists_frame_hmapReal`**: the corrected `hmap` is dimensionally consistent: for
  `rk > 0` and every `κ > 0`, data, some real-linear isomorphism `frame` satisfies it (contrast
  `frrR08_hmap_false_of_isReal`).
* `FaltingsR08RealLevel`, **`faltingsRRCorollary_of_R08_actualReal`**: the Corollary chain with the
  corrected level (any number field `K`), the χ'/covolume side unchanged
  (`frrR08_actual_covolume_eq` is normalised correctly at real places: `m_w = 1`).
* `FaltingsR08XSigmaRealLevel` (Theorem-1 data `xSigmaT2Data`, `ae_ne_zero` proved),
  **`faltingsRRCorollary_of_R08_xSigmaReal`**, and the `hmap` form
  **`faltingsRRCorollary_of_R08_xSigmaReal_map`**.

The `F_∞`-reality of the basis at a real place is not expressible in the project (no
antiholomorphic involution of `X_w`); it is encoded by the real coordinate target and the
corrected `hmap` (whose truth for the actual frame is the content of T1-N at real places).
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open MeasureTheory Set Metric
open scoped Classical BigOperators

namespace ArithCoh.Faltings.Theorem2

/-! ### Generic part: real form volumes -/

section RealForm
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (G : X → X → ℝ)

/-- The complexification `ℝ^r → ℂ^r` of coordinates. -/
def faltingsT2Complexify {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 fun j => ((c j : ℝ) : ℂ)

theorem faltingsT2Complexify_apply {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) (j : Fin r) :
    faltingsT2Complexify c j = ((c j : ℝ) : ℂ) := rfl

theorem faltingsT2Complexify_norm {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) :
    ‖faltingsT2Complexify c‖ = ‖c‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [faltingsT2Complexify_apply, Complex.norm_real]

theorem faltingsT2Complexify_eq_zero {r : ℕ} {c : EuclideanSpace ℝ (Fin r)}
    (h : faltingsT2Complexify c = 0) : c = 0 := by
  rw [← norm_eq_zero, ← faltingsT2Complexify_norm, h, norm_zero]

/-- The `L²` unit ball of the real form `{f ∈ Γ(X, L)^{F_∞} : ∫ ‖f‖² dμ ≤ 1}` in the real
coordinates of an `F_∞`-real orthonormal basis `φ`. -/
def faltingsT2RealL2UnitBall {r : ℕ} (φ : Fin r → X → ℂ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {c | (∫ x, ‖∑ j, ((c j : ℝ) : ℂ) * φ j x‖ ^ 2 ∂μ) ≤ 1}

omit [IsFiniteMeasure μ] in
theorem faltingsT2_realL2UnitBall_eq {r : ℕ} (φ : Fin r → X → ℂ) (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (hon : FaltingsT2Orthonormal μ φ) :
    faltingsT2RealL2UnitBall μ φ = closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := by
  ext c
  have h := congrArg (fun s => faltingsT2Complexify c ∈ s) (faltingsT2_l2UnitBall_eq μ φ hL2 hon)
  simp only [faltingsT2L2UnitBall, mem_setOf_eq, faltingsT2Complexify_apply, mem_closedBall,
    dist_zero_right, faltingsT2Complexify_norm, eq_iff_iff] at h
  simpa only [faltingsT2RealL2UnitBall, mem_setOf_eq, mem_closedBall, dist_zero_right] using h

variable {μ G}

/-- **The volume form of the real form**: `√s · Leb` on `ℝ^r` if the Theorem-1 volume of
`Γ(X, L) = ℂ^r` is `s · Leb` (a basis has real volume `‖det‖`, complex volume `‖det‖²`). -/
def FaltingsT2VolumeData.realVol {r : ℕ} (S : FaltingsT2VolumeData μ G r) :
    Measure (EuclideanSpace ℝ (Fin r)) :=
  ENNReal.ofReal (Real.sqrt S.scale) • volume

theorem FaltingsT2VolumeData.realVol_isAddHaar (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ}
    (S : FaltingsT2VolumeData μ G r) : S.realVol.IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul volume
    (by simpa using Real.sqrt_pos.mpr (S.scale_pos hG)) ENNReal.ofReal_ne_top

/-- `V_ℝ(L)`: the real-form volume of `{f ∈ Γ(X, L)^{F_∞} : ∫ ‖f‖² dμ ≤ 1}`. -/
def faltingsT2RealVolume {r : ℕ} (S : FaltingsT2VolumeData μ G r) : ℝ :=
  (S.realVol (faltingsT2RealL2UnitBall μ S.φ)).toReal

theorem faltingsT2_realVol_closedBall (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ}
    (S : FaltingsT2VolumeData μ G r) :
    S.realVol (closedBall 0 1) = ENNReal.ofReal (faltingsT2RealVolume S) := by
  haveI := S.realVol_isAddHaar hG
  rw [faltingsT2RealVolume, faltingsT2_realL2UnitBall_eq μ S.φ S.memLp S.orthonormal,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

/-- `Γ(r/2 + 1)² ≤ r!` (log-convexity of `Γ` between `1` and `r + 1`). -/
theorem faltingsT2_gamma_half_le (r : ℕ) :
    Real.Gamma ((r : ℝ) / 2 + 1) ≤ Real.sqrt (r.factorial : ℝ) := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := (r : ℝ) + 1)
    (a := 1 / 2) (b := 1 / 2) one_pos (by positivity) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (1 / 2 : ℝ) * 1 + 1 / 2 * ((r : ℝ) + 1) = (r : ℝ) / 2 + 1 := by ring
  rw [h1, Real.Gamma_one, Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial,
    ← Real.sqrt_eq_rpow] at h
  exact h

theorem faltingsT2_realVolume_eq (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ} (hr : 0 < r)
    (S : FaltingsT2VolumeData μ G r) :
    faltingsT2RealVolume S =
      Real.sqrt S.scale * (Real.sqrt Real.pi ^ r / Real.Gamma ((r : ℝ) / 2 + 1)) := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin r)) := by
    haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    infer_instance
  have h := faltingsT2_realVol_closedBall hG S
  rw [FaltingsT2VolumeData.realVol, Measure.smul_apply, InnerProductSpace.volume_closedBall,
    finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h
  have hpos : 0 ≤ Real.sqrt S.scale * (Real.sqrt Real.pi ^ r / Real.Gamma ((r : ℝ) / 2 + 1)) := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (r : ℝ) / 2 + 1 by positivity)
    positivity
  have h0 : 0 ≤ faltingsT2RealVolume S := ENNReal.toReal_nonneg
  exact ((ENNReal.ofReal_eq_ofReal_iff hpos h0).mp h).symm

theorem faltingsT2_volume_eq_scale (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ} (hr : 0 < r)
    (S : FaltingsT2VolumeData μ G r) :
    faltingsT2Volume μ G S = S.scale * (Real.pi ^ r / (r.factorial : ℝ)) := by
  rw [faltingsT2Volume, faltingsT2_l2UnitBall_eq μ S.φ S.memLp S.orthonormal, S.vol_eq,
    Measure.smul_apply, faltingsT2_volume_closedBall hr, smul_eq_mul,
    ← ENNReal.ofReal_mul (S.scale_pos hG).le, ENNReal.toReal_ofReal]
  have := Real.pi_pos
  have := S.scale_pos hG
  positivity

/-- **`√V(L) ≤ V_ℝ(L)`**: the real-form volume dominates the square root of the complex one. -/
theorem faltingsT2_sqrt_volume_le_realVolume (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ}
    (hr : 0 < r) (S : FaltingsT2VolumeData μ G r) :
    Real.sqrt (faltingsT2Volume μ G S) ≤ faltingsT2RealVolume S := by
  rw [faltingsT2_volume_eq_scale hG hr, faltingsT2_realVolume_eq hG hr,
    Real.sqrt_mul (S.scale_pos hG).le, Real.sqrt_div' _ (Nat.cast_nonneg _),
    show Real.pi ^ r = (Real.sqrt Real.pi ^ r) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt Real.pi_pos.le],
    Real.sqrt_sq (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hΓ := Real.Gamma_pos_of_pos (show (0 : ℝ) < (r : ℝ) / 2 + 1 by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hΓ (faltingsT2_gamma_half_le r)

/-- Lower bounds pass to the real-form volume: `e^{−a} ≤ V(L)`, `a ≥ 0` ⇒ `e^{−a} ≤ V_ℝ(L)`. -/
theorem faltingsT2_exp_le_realVolume (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ} (hr : 0 < r)
    (S : FaltingsT2VolumeData μ G r) {a : ℝ} (ha : 0 ≤ a)
    (h : Real.exp (-a) ≤ faltingsT2Volume μ G S) : Real.exp (-a) ≤ faltingsT2RealVolume S := by
  refine le_trans ?_ ((Real.sqrt_le_sqrt h).trans (faltingsT2_sqrt_volume_le_realVolume hG hr S))
  have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 := (Real.exp_pos (-a)).le
  calc Real.exp (-a) = Real.sqrt (Real.exp (-a) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (Real.exp (-a)) := Real.sqrt_le_sqrt (by nlinarith)

end RealForm
end ArithCoh.Faltings.Theorem2

namespace ArithCoh.Faltings.R08

open ArithCoh.Faltings.Theorem2 ArithCoh.Faltings.RRCorollary

/-! ### Generic part: the target `Π_{w real} ℝ^r × Π_{w complex} ℂ^r` -/

section Target
variable (K : Type) [Field K] [NumberField K]

/-- The corrected target of `frame`: the real forms `ℝ^r` at real places, `ℂ^r` at complex places. -/
abbrev FrrR08RealTarget (r : ℕ) :=
  ({w : InfinitePlace K // w.IsReal} → EuclideanSpace ℝ (Fin r)) ×
    ({w : InfinitePlace K // w.IsComplex} → EuclideanSpace ℂ (Fin r))

/-- **The real dimension count**: `dim_ℝ (Π_{w real} ℝ^r × Π_{w complex} ℂ^r) = r [K:ℚ]`. -/
theorem frrR08RealTarget_finrank (r : ℕ) :
    finrank ℝ (FrrR08RealTarget K r) = r * finrank ℚ K := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [finrank_euclideanSpace_fin, faltingsT2_finrank_real, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rw [← InfinitePlace.card_add_two_mul_card_eq_rank]
  simp only [InfinitePlace.nrRealPlaces, InfinitePlace.nrComplexPlaces]
  ring

variable {K}

/-- The coordinates of `y` at the place `w`, as a vector of `ℂ^r` (complexified at real places). -/
def frrR08RealCoeff {r : ℕ} (y : FrrR08RealTarget K r) (w : InfinitePlace K) :
    EuclideanSpace ℂ (Fin r) :=
  if h : w.IsReal then faltingsT2Complexify (y.1 ⟨w, h⟩)
  else y.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩

theorem frrR08RealCoeff_norm_le {r : ℕ} (y : FrrR08RealTarget K r) (w : InfinitePlace K) :
    ‖frrR08RealCoeff y w‖ ≤ ‖y‖ := by
  unfold frrR08RealCoeff
  split_ifs with h
  · rw [faltingsT2Complexify_norm]
    exact (norm_le_pi_norm y.1 _).trans (norm_fst_le y)
  · exact (norm_le_pi_norm y.2 _).trans (norm_snd_le y)

section Data
variable {Y : InfinitePlace K → Type*} [∀ w, MeasurableSpace (Y w)] {μ : ∀ w, Measure (Y w)}
  [∀ w, IsFiniteMeasure (μ w)] {G : ∀ w, Y w → Y w → ℝ}

/-- The volume at the place `w`: `V_ℝ(L_w)` (real form) at a real place, `V(L_w)` at a complex one. -/
def frrR08PlaceVolume (w : InfinitePlace K) {r : ℕ} (S : FaltingsT2VolumeData (μ w) (G w) r) : ℝ :=
  if w.IsReal then faltingsT2RealVolume S else faltingsT2Volume (μ w) (G w) S

omit [NumberField K] in
/-- `e^{−a} ≤ V(L_w)` (`a ≥ 0`, Theorem 2) gives `e^{−a} ≤` the place volume. -/
theorem frrR08_exp_le_placeVolume (hG : ∀ w x y, x ≠ y → 0 < G w x y) (w : InfinitePlace K)
    {r : ℕ} (hr : 0 < r) (S : FaltingsT2VolumeData (μ w) (G w) r) {a : ℝ} (ha : 0 ≤ a)
    (h : Real.exp (-a) ≤ faltingsT2Volume (μ w) (G w) S) :
    Real.exp (-a) ≤ frrR08PlaceVolume w S := by
  unfold frrR08PlaceVolume
  split_ifs
  · exact faltingsT2_exp_le_realVolume (hG w) hr S ha h
  · exact h

/-- The corrected product measure `Π_{w real} vol_{ℝ,w} × Π_{w complex} vol_w` on the target. -/
def frrR08RealProductMeasure {r : ℕ} (S : ∀ w, FaltingsT2VolumeData (μ w) (G w) r) :
    Measure (FrrR08RealTarget K r) :=
  (Measure.pi fun w : {w : InfinitePlace K // w.IsReal} => (S w.1).realVol).prod
    (Measure.pi fun w : {w : InfinitePlace K // w.IsComplex} => (S w.1).vol)

theorem frrR08RealProductMeasure_isAddHaar (hG : ∀ w x y, x ≠ y → 0 < G w x y) {r : ℕ}
    (S : ∀ w, FaltingsT2VolumeData (μ w) (G w) r) :
    (frrR08RealProductMeasure S).IsAddHaarMeasure := by
  haveI := fun w : {w : InfinitePlace K // w.IsReal} => (S w.1).realVol_isAddHaar (hG w.1)
  haveI := fun w : {w : InfinitePlace K // w.IsComplex} => (S w.1).vol_isAddHaar (hG w.1)
  haveI : ∀ w : {w : InfinitePlace K // w.IsReal}, SigmaFinite (S w.1).realVol :=
    fun _ => inferInstance
  haveI : ∀ w : {w : InfinitePlace K // w.IsComplex}, SigmaFinite (S w.1).vol :=
    fun _ => inferInstance
  haveI : (Measure.pi fun w : {w : InfinitePlace K // w.IsReal} => (S w.1).realVol).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  haveI : (Measure.pi fun w : {w : InfinitePlace K // w.IsComplex} => (S w.1).vol).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  unfold frrR08RealProductMeasure
  infer_instance

/-- **The unit ball of the target has volume `Π_w V_w`** (`V_ℝ` at real places). -/
theorem frrR08RealProductMeasure_closedBall (hG : ∀ w x y, x ≠ y → 0 < G w x y) {r : ℕ}
    (S : ∀ w, FaltingsT2VolumeData (μ w) (G w) r) :
    frrR08RealProductMeasure S (closedBall 0 1) =
      ∏ w, ENNReal.ofReal (frrR08PlaceVolume w (S w)) := by
  haveI := fun w : {w : InfinitePlace K // w.IsReal} => (S w.1).realVol_isAddHaar (hG w.1)
  haveI := fun w : {w : InfinitePlace K // w.IsComplex} => (S w.1).vol_isAddHaar (hG w.1)
  unfold frrR08RealProductMeasure
  rw [show (0 : FrrR08RealTarget K r) = (0, 0) from rfl, ← closedBall_prod_same,
    Measure.prod_prod, closedBall_pi _ zero_le_one, closedBall_pi _ zero_le_one,
    Measure.pi_pi, Measure.pi_pi,
    ← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => w.IsReal)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [frrR08PlaceVolume, if_pos w.2]
    exact faltingsT2_realVol_closedBall (hG w.1) (S w.1)
  · refine Fintype.prod_equiv (Equiv.subtypeEquivRight
      fun w => InfinitePlace.not_isReal_iff_isComplex.symm) _ _ fun w => ?_
    change _ = ENNReal.ofReal (frrR08PlaceVolume w.1 (S w.1))
    rw [frrR08PlaceVolume, if_neg (InfinitePlace.not_isReal_iff_isComplex.mpr w.2)]
    exact faltingsRRCor_vol_closedBall (hG w.1) (S w.1)

/-- **The corrected `volume_ge` from the corrected `hmap`.** If `frame` pushes a measure `H` to
`κ^r · (Π_{w real} vol_{ℝ,w} × Π_{w complex} vol_w)` (`κ > 0`), then
`Π_w V_w ≤ e^{(−log κ) r} H(frame⁻¹(unit ball))`. -/
theorem frrR08_real_volume_ge_of_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (H : Measure E)
    (hG : ∀ w x y, x ≠ y → 0 < G w x y) {r : ℕ} (S : ∀ w, FaltingsT2VolumeData (μ w) (G w) r)
    (frame : E →ₗ[ℝ] FrrR08RealTarget K r) {κ : ℝ} (hκ : 0 < κ)
    (hmap : Measure.map frame H = ENNReal.ofReal (κ ^ r) • frrR08RealProductMeasure S) :
    ∏ w, ENNReal.ofReal (frrR08PlaceVolume w (S w)) ≤
      ENNReal.ofReal (Real.exp (-Real.log κ * (r : ℝ))) * H (frame ⁻¹' closedBall 0 1) := by
  rw [← Measure.map_apply (LinearMap.continuous_of_finiteDimensional frame).measurable
      measurableSet_closedBall, hmap, Measure.smul_apply, frrR08RealProductMeasure_closedBall hG,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have h1 : Real.exp (-Real.log κ * (r : ℝ)) * κ ^ r = 1 := by
    rw [show -Real.log κ * (r : ℝ) = -((r : ℝ) * Real.log κ) by ring, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log hκ]
    exact inv_mul_cancel₀ (pow_pos hκ r).ne'
  rw [h1, ENNReal.ofReal_one, one_mul]

end Data

/-- Two Haar measures on real spaces of the same positive dimension are related by a linear
isomorphism. -/
theorem frrR08_exists_linearEquiv_map_eq {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T]
    [BorelSpace T] (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure T) [ν.IsAddHaarMeasure]
    (h : finrank ℝ E = finrank ℝ T) (hpos : 0 < finrank ℝ T) :
    ∃ f : E ≃ₗ[ℝ] T, Measure.map f μ = ν := by
  let e : E ≃ₗ[ℝ] T := LinearEquiv.ofFinrankEq E T h
  haveI : (Measure.map e μ).IsAddHaarMeasure :=
    e.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  set c : NNReal := Measure.addHaarScalarFactor (Measure.map e μ) ν with hc
  have hce : Measure.map e μ = c • ν := Measure.isAddLeftInvariant_eq_smul (Measure.map e μ) ν
  have hc0 : (c : ℝ) ≠ 0 := by
    intro h0
    have : c = 0 := NNReal.coe_eq_zero.mp h0
    rw [this, zero_smul] at hce
    exact (Measure.IsAddHaarMeasure.toIsOpenPosMeasure (μ := Measure.map e μ)).open_pos
      Set.univ isOpen_univ Set.univ_nonempty (by rw [hce]; rfl)
  have hcpos : (0 : ℝ) < c := lt_of_le_of_ne c.2 (Ne.symm hc0)
  set d := finrank ℝ T
  set a : ℝ := (c : ℝ) ^ ((1 : ℝ) / d) with ha
  have hapos : 0 < a := Real.rpow_pos_of_pos hcpos _
  have had : a ^ d = c := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hcpos.le, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hpos.ne'), Real.rpow_one]
  let g : T ≃ₗ[ℝ] T := LinearEquiv.smulOfNeZero ℝ T a hapos.ne'
  have hdet : LinearMap.det (g : T →ₗ[ℝ] T) = c := by
    change LinearMap.det (a • LinearMap.id : T →ₗ[ℝ] T) = c
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, had]
  refine ⟨e.trans g, ?_⟩
  have hm : (⇑(e.trans g) : E → T) = (g : T → T) ∘ e := rfl
  have hgm : Measurable (g : T → T) :=
    (LinearMap.continuous_of_finiteDimensional (g : T →ₗ[ℝ] T)).measurable
  have hem : Measurable (e : E → T) :=
    (LinearMap.continuous_of_finiteDimensional (e : E →ₗ[ℝ] T)).measurable
  rw [hm, ← Measure.map_map hgm hem, hce,
    Measure.map_smul]
  change c • Measure.map ((g : T →ₗ[ℝ] T) : T → T) ν = ν
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar ν (by rw [hdet]; exact hc0), hdet, ENNReal.smul_def, smul_smul]
  rw [show (c : ENNReal) * ENNReal.ofReal |(c : ℝ)⁻¹| = 1 by
    rw [abs_of_pos (inv_pos.mpr hcpos), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hcpos.le,
      mul_inv_cancel₀ hc0, ENNReal.ofReal_one], one_smul]

end Target
end ArithCoh.Faltings.R08

namespace ArithCoh.Faltings.R08

open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Theorem2
open ArithCoh.Faltings.Zeta ArithCoh.Faltings.RRCorollary ArithCoh.Faltings.Noether
open ArithCoh.Theta.LambdaLine

section RealCorollary
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance faltingsR08RealTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance faltingsR08RealMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding
      (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

/-- **Dimension consistency**: `dim_ℝ H⁰(X, O(nD)) ⊗ ℝ = dim_ℝ (Π_{w real} ℝ^rk × Π_{w complex} ℂ^rk)`
(both `rk [K:ℚ]`). -/
theorem frrR08_finrank_realTarget_eq (D : RR.Divisor C₀) (n : ℕ) :
    finrank ℝ (originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) =
      finrank ℝ (FrrR08RealTarget K (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)) := by
  rw [frrR08_finrank_mixedSpacePi, frrR08RealTarget_finrank]

/-- **The corrected `hmap` is satisfiable** (contrast `frrR08_hmap_false_of_isReal`): for `rk > 0`,
every Theorem-1 data and every `κ > 0`, some real-linear isomorphism
`frame : H⁰ ⊗ ℝ ≃ Π_{w real} ℝ^rk × Π_{w complex} ℂ^rk` pushes the actual Haar measure to
`κ^rk · (Π_{w real} vol_{ℝ,w} × Π_{w complex} vol_w)`. -/
theorem frrR08_exists_frame_hmapReal (D : RR.Divisor C₀) (n : ℕ)
    (hrk : 0 < originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)
    (data : ∀ w : InfinitePlace K,
      FaltingsT2VolumeData (faltingsRRCorMeasure C hSmooth P A w)
        (faltingsRRCorGreen C hSmooth P A hGI w)
        (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 ≃ₗ[ℝ]
        FrrR08RealTarget K (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0),
      Measure.map frame (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n) =
        ENNReal.ofReal (κ ^ originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) •
          frrR08RealProductMeasure data := by
  haveI := frrR08RealProductMeasure_isAddHaar (fun w => faltingsRRCorGreen_pos C hSmooth P A hGI w) data
  haveI : (ENNReal.ofReal (κ ^ originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) •
      frrR08RealProductMeasure data).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ (by simpa using pow_pos hκ _) ENNReal.ofReal_ne_top
  refine frrR08_exists_linearEquiv_map_eq _ _ (frrR08_finrank_realTarget_eq C hregular hdim D n) ?_
  rw [frrR08RealTarget_finrank]
  exact Nat.mul_pos hrk Module.finrank_pos

/-- **The corrected level-`n` input.** As `FaltingsR08ActualLevel`, but `frame` lands in
`Π_{w real} ℝ^rk × Π_{w complex} ℂ^rk` (real forms at real places) and `volume_ge` uses the place
volumes (`V_ℝ(L_w^n)` at real places). -/
structure FaltingsR08RealLevel (loss : ℝ) (D : RR.Divisor C₀) (n : ℕ) where
  /-- Theorem-1 volume data on `Γ(X_w, O(nD)) ≅ ℂ^rk`; at a real place `φ` is an `F_∞`-real
  orthonormal basis. -/
  data : ∀ w : InfinitePlace K,
    FaltingsT2VolumeData (faltingsRRCorMeasure C hSmooth P A w)
      (faltingsRRCorGreen C hSmooth P A hGI w)
      (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)
  /-- `H⁰ ⊗ ℝ → Π_{w real} Γ(X_w, O(nD))^{F_∞} × Π_{w complex} Γ(X_w, O(nD))`, in the coordinates
  of `(data w).φ`. -/
  frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 →ₗ[ℝ]
    FrrR08RealTarget K (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)
  /-- **T1-N, real form**: `Π_w V_w ≤ e^{loss·rk} · ν-Haar(frame⁻¹(unit ball))`, `V_w = V_ℝ(L_w^n)`
  at real places (`frrR08_real_volume_ge_of_map`). -/
  volume_ge : ∏ w, ENNReal.ofReal (frrR08PlaceVolume w (data w)) ≤
    ENNReal.ofReal (Real.exp (loss *
        (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 : ℝ))) *
      frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n
        (frame ⁻¹' closedBall 0 1)
  ae_ne_zero : ∀ (w : InfinitePlace K)
    (c : EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))),
    c ≠ 0 → ∀ᵐ x ∂(faltingsRRCorMeasure C hSmooth P A w), (∑ j, c j * (data w).φ j x) ≠ 0
  /-- R06 dictionary `s ↦ s / 1_{nD}` for the actual lattice points. -/
  section_divisor : ∀ x ∈ frrR08ActualH0Lattice C hregular hdim D n, x ≠ 0 →
    (∀ w : InfinitePlace K, (∫ y, Real.log ‖∑ j, frrR08RealCoeff (frame x) w j * (data w).φ j y‖
      ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 0) →
    ∃ f : C.X.functionFieldˣ, FaltingsArakelovPositive (n • D +
      RR.arakelovPrincipal C₀ hregular hSmooth P A f)

/-- The corrected level from the corrected `hmap` (`loss = −log κ`). -/
def FaltingsR08RealLevel.ofMap (D : RR.Divisor C₀) (n : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (data : ∀ w : InfinitePlace K,
      FaltingsT2VolumeData (faltingsRRCorMeasure C hSmooth P A w)
        (faltingsRRCorGreen C hSmooth P A hGI w)
        (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))
    (frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 →ₗ[ℝ]
      FrrR08RealTarget K (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))
    (hmap : Measure.map frame
        (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n) =
      ENNReal.ofReal (κ ^ originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) •
        frrR08RealProductMeasure data)
    (ae_ne_zero : ∀ (w : InfinitePlace K)
      (c : EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))),
      c ≠ 0 → ∀ᵐ x ∂(faltingsRRCorMeasure C hSmooth P A w), (∑ j, c j * (data w).φ j x) ≠ 0)
    (section_divisor : ∀ x ∈ frrR08ActualH0Lattice C hregular hdim D n, x ≠ 0 →
      (∀ w : InfinitePlace K, (∫ y, Real.log ‖∑ j, frrR08RealCoeff (frame x) w j * (data w).φ j y‖
        ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 0) →
      ∃ f : C.X.functionFieldˣ, FaltingsArakelovPositive (n • D +
        RR.arakelovPrincipal C₀ hregular hSmooth P A f)) :
    FaltingsR08RealLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI (-Real.log κ) D n where
  data := data
  frame := frame
  volume_ge := frrR08_real_volume_ge_of_map _ (fun w => faltingsRRCorGreen_pos C hSmooth P A hGI w)
    data frame hκ hmap
  ae_ne_zero := ae_ne_zero
  section_divisor := section_divisor

/-- The input of the corrected Corollary (real places), ranks the actual `h⁰(X_K, O(nD))`. -/
structure FaltingsR08RealCorollaryInput (D : RR.Divisor C₀) where
  deg : ℕ
  deg_pos : 0 < deg
  start : ℕ
  loss : ℝ
  level : ∀ n : ℕ, start ≤ n →
    FaltingsR08RealLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI loss D n
  rank_pos : ∀ n : ℕ, start ≤ n →
    0 < originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0
  rank_le : ∀ n : ℕ, start ≤ n →
    originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 ≤ n * deg
  vLower : ℝ
  vLower_pos : 0 < vLower
  v_ge : ∀ n (hn : start ≤ n) (w : InfinitePlace K) Q,
    (faltingsT2EvalMatrix ((level n hn).data w).φ Q).det ≠ 0 → vLower ≤ ((level n hn).data w).v Q

variable (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)

local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI
local notation "I'" => actualRRIntersection C₀ hregular hdim hSmooth P A hCon
local notation "χ'" => actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos

include omega_rel eOmega in
/-- **The Corollary to Theorem 3, corrected at real places** (any number field `K`): the chain of
`faltingsRRCorollary_of_R08_actual` with the corrected level `FaltingsR08RealLevel` (real forms at
real places, `V_ℝ(L_w^n)` in `volume_ge`). The covolume side is unchanged
(`frrR08_actual_covolume_eq`, Minkowski exponent `2^{rk [K:ℚ]}`). -/
theorem faltingsRRCorollary_of_R08_actualReal (D : RR.Divisor C₀)
    (hF : FaltingsZetaGenericCurveFacts C₀ hregular hdim)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1)
    (hD : 0 < (I').pair D D)
    (In : FaltingsR08RealCorollaryInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P A D := by
  obtain ⟨N, hNdef⟩ : ∃ N, N = Fintype.card (InfinitePlace K) := ⟨_, rfl⟩
  have hN : 0 < N := hNdef ▸ Fintype.card_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨dK, hdK⟩ : ∃ dK : ℕ, dK = finrank ℚ K := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q, q = (I').pair D D / 2 := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hq_def]; positivity
  obtain ⟨dg, hdg⟩ : ∃ dg : ℝ, dg = (In.deg : ℝ) := ⟨_, rfl⟩
  have hdg1 : (1 : ℝ) ≤ dg := by rw [hdg]; exact_mod_cast In.deg_pos
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = q / (2 * N * dg ^ 2) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hT2 := fun w : InfinitePlace K => faltingsTheorem2 C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) ε hε In.vLower In.vLower_pos
  choose d₀ hd₀ using hT2
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = Finset.univ.sup d₀ := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ =
      |actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon omega_rel eOmega D| / 2 +
        |χ' 0| := ⟨_, rfl⟩
  obtain ⟨lb, hlb_def⟩ : ∃ lb : ℝ, lb = |Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K)| :=
    ⟨_, rfl⟩
  have hlb : 0 ≤ lb := hlb_def ▸ abs_nonneg _
  obtain ⟨n₂, hn₂⟩ := faltingsRRCor_eventually_lt q B₁
    (dg * lb + dg * dK * Real.log 2 + dg * |In.loss|) hq
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = frrR08Start C₀ hregular hdim hF D hDdeg := ⟨_, rfl⟩
  refine ⟨max (max In.start n₀) (max n₂ (max D₀ 1)), fun n hn => ?_⟩
  have hns : In.start ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnD : D₀ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hfin : Finite (frrR08H1 C₀ hregular hdim (n • D)) :=
    (frrR08Start_spec C₀ hregular hdim hF D hDdeg n (hn₀ ▸ hn0)).2.2
  obtain ⟨L, hL⟩ : ∃ L, L = In.level n hns := ⟨_, rfl⟩
  have hLrk_pos : 0 < originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 :=
    In.rank_pos n hns
  have hLrk_le : originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 ≤ n * In.deg :=
    In.rank_le n hns
  have hLv : ∀ w Q, (faltingsT2EvalMatrix (L.data w).φ Q).det ≠ 0 → In.vLower ≤ (L.data w).v Q :=
    hL ▸ In.v_ge n hns
  -- R09 + R10: the Minkowski threshold, in the actual space `(K ⊗ ℝ)^rk`
  have hmink : ENNReal.ofReal (ZLattice.covolume (frrR08ActualH0Lattice C hregular hdim D n)
        (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n)) *
      2 ^ finrank ℝ (originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) <
      frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n
        (L.frame ⁻¹' closedBall 0 1) := by
    have hvol := L.volume_ge
    rw [frrR08_actual_covolume_eq C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n hfin,
      frrR08_finrank_mixedSpacePi, ← hdK]
    set rk : ℕ := originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 with hrk
    have hrk' : (rk : ℝ) ≤ n * dg := by
      rw [hdg]; exact_mod_cast hLrk_le
    have hrk0 : (0 : ℝ) ≤ rk := Nat.cast_nonneg _
    -- the volume side, with the real-form volumes at real places
    have hV : ∀ w, ENNReal.ofReal (Real.exp (-(ε * ((n * In.deg : ℕ) : ℝ) ^ 2))) ≤
        ENNReal.ofReal (frrR08PlaceVolume w (L.data w)) := by
      intro w
      refine ENNReal.ofReal_le_ofReal ?_
      have hdw : d₀ w ≤ n * In.deg :=
        le_trans (hD₀ ▸ Finset.le_sup (f := d₀) (Finset.mem_univ w))
          (le_trans hnD (Nat.le_mul_of_pos_right n In.deg_pos))
      exact frrR08_exp_le_placeVolume (fun w => faltingsRRCorGreen_pos C hSmooth P A hGI w) w
        hLrk_pos (L.data w) (by positivity)
        (hd₀ w (n * In.deg) hdw rk hLrk_pos hLrk_le (L.data w) (hLv w))
    have hprod : ENNReal.ofReal (Real.exp (-(q / 2 * (n : ℝ) ^ 2))) ≤
        ∏ w, ENNReal.ofReal (frrR08PlaceVolume w (L.data w)) := by
      refine le_trans (le_of_eq ?_) (Finset.prod_le_prod' fun w _ => hV w)
      rw [Finset.prod_const, Finset.card_univ, ← hNdef, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      congr 2
      push_cast
      rw [hε_def, hdg]
      have hd0 : (In.deg : ℝ) ≠ 0 := by exact_mod_cast In.deg_pos.ne'
      field_simp
    -- the covolume side
    have hh1 : 0 ≤ Real.log (Nat.card (frrR08H1 C₀ hregular hdim (n • D)) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')
    have hchi := faltingsRRCor_chi_lower C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel
      eOmega hGI D n
    have hlogb : (rk : ℝ) * Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K) ≤ n * dg * lb := by
      rw [hlb_def]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hrk0).trans
        (mul_le_mul_of_nonneg_right hrk' (abs_nonneg _))
    have hloss : In.loss * rk ≤ dg * |In.loss| * n := by
      calc In.loss * rk ≤ |In.loss| * rk := mul_le_mul_of_nonneg_right (le_abs_self _) hrk0
        _ ≤ |In.loss| * (n * dg) := mul_le_mul_of_nonneg_left hrk' (abs_nonneg _)
        _ = dg * |In.loss| * n := by ring
    have h2pow : ((2 : ℝ) ^ (rk * dK)) = Real.exp ((rk * dK : ℕ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    have h2le : ((rk * dK : ℕ) : ℝ) * Real.log 2 ≤ dg * dK * Real.log 2 * n := by
      push_cast
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have hdK0 : (0 : ℝ) ≤ dK := Nat.cast_nonneg _
      calc (rk : ℝ) * dK * Real.log 2 = (dK * Real.log 2) * rk := by ring
        _ ≤ (dK * Real.log 2) * (n * dg) := mul_le_mul_of_nonneg_left hrk' (by positivity)
        _ = dg * dK * Real.log 2 * n := by ring
    have hmain := hn₂ n hn2
    have hqn : (n : ℝ) ^ 2 * (I').pair D D / 2 = q * (n : ℝ) ^ 2 := by rw [hq_def]; ring
    rw [hqn, ← hB₁] at hchi
    have he0 : ENNReal.ofReal (Real.exp (In.loss * rk)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    have hkey : ENNReal.ofReal (Real.exp (In.loss * rk)) *
        (ENNReal.ofReal (Real.exp (-χ' (n • D) -
          Real.log (Nat.card (frrR08H1 C₀ hregular hdim (n • D))) +
          (rk : ℝ) * Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K))) * 2 ^ (rk * dK)) <
        ENNReal.ofReal (Real.exp (-(q / 2 * (n : ℝ) ^ 2))) := by
      rw [show (2 : ENNReal) ^ (rk * dK) = ENNReal.ofReal ((2 : ℝ) ^ (rk * dK)) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, h2pow, ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp]
      linarith
    exact (ENNReal.mul_right_strictMono he0 ENNReal.ofReal_ne_top).lt_iff_lt.mp
      (lt_of_lt_of_le hkey (le_trans hprod hvol))
  obtain ⟨x, hxΛ, hx0, hxs⟩ := faltingsRRCor_minkowski (frrR08ActualH0Lattice C hregular hdim D n)
    (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n)
    (L.frame ⁻¹' closedBall 0 1)
    (fun y hy => by simpa [Set.mem_preimage, map_neg] using hy)
    ((convex_closedBall 0 1).linear_preimage L.frame) hmink
  -- R06: the lattice point satisfies the log-norm inequalities
  refine L.section_divisor x hxΛ hx0 fun w => ?_
  haveI : IsProbabilityMeasure (faltingsRRCorMeasure C hSmooth P A w) := ⟨hμ1 w⟩
  have hxs' : L.frame x ∈ closedBall 0 1 := hxs
  have hxw : ‖frrR08RealCoeff (L.frame x) w‖ ≤ 1 :=
    (frrR08RealCoeff_norm_le (L.frame x) w).trans (by simpa using hxs')
  have hL2 : (∫ y, ‖∑ j, frrR08RealCoeff (L.frame x) w j * (L.data w).φ j y‖ ^ 2
      ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 1 := by
    rw [faltingsT2_l2_combination _ _ (L.data w).memLp (L.data w).orthonormal]
    have h := EuclideanSpace.norm_sq_eq (frrR08RealCoeff (L.frame x) w)
    have : ‖frrR08RealCoeff (L.frame x) w‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (frrR08RealCoeff (L.frame x) w)]
    linarith
  by_cases hxw0 : frrR08RealCoeff (L.frame x) w = 0
  · simp [hxw0]
  · refine faltingsRRCor_logNorm_nonpos _ _ ?_ (L.ae_ne_zero w _ hxw0) hL2
    exact memLp_finset_sum _ fun j _ =>
      ((L.data w).memLp j).const_mul (frrR08RealCoeff (L.frame x) w j)

/-! ### Reduced form: `deg`, `rank_pos`, `rank_le` discharged (Riemann–Roch on `X_K`) -/

/-- The input of the corrected Corollary with `deg`, `rank_pos`, `rank_le` removed. -/
structure FaltingsR08RealReducedInput (D : RR.Divisor C₀) where
  start : ℕ
  loss : ℝ
  level : ∀ n : ℕ, start ≤ n →
    FaltingsR08RealLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI loss D n
  vLower : ℝ
  vLower_pos : 0 < vLower
  v_ge : ∀ n (hn : start ≤ n) (w : InfinitePlace K) Q,
    (faltingsT2EvalMatrix ((level n hn).data w).φ Q).det ≠ 0 → vLower ≤ ((level n hn).data w).v Q

/-- The full corrected input from the reduced one and the generic-curve facts. -/
def FaltingsR08RealReducedInput.toInput {D : RR.Divisor C₀}
    (hF : FaltingsZetaGenericCurveFacts C₀ hregular hdim)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (R : FaltingsR08RealReducedInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D) :
    FaltingsR08RealCorollaryInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D where
  deg := frrR08RedDeg C₀ hregular hdim D
  deg_pos := frrR08RedDeg_pos C₀ hregular hdim D
  start := max R.start (frrR08_rank_eventually_of_facts C₀ hregular hdim hF D hDdeg).choose
  loss := R.loss
  level := fun n hn => R.level n (le_trans (le_max_left _ _) hn)
  rank_pos := fun n hn =>
    ((frrR08_rank_eventually_of_facts C₀ hregular hdim hF D hDdeg).choose_spec n
      (le_trans (le_max_right _ _) hn)).1
  rank_le := fun n hn =>
    ((frrR08_rank_eventually_of_facts C₀ hregular hdim hF D hDdeg).choose_spec n
      (le_trans (le_max_right _ _) hn)).2
  vLower := R.vLower
  vLower_pos := R.vLower_pos
  v_ge := fun n hn => R.v_ge n (le_trans (le_max_left _ _) hn)

include omega_rel eOmega in
/-- **The Corollary to Theorem 3, corrected at real places, reduced**: `deg`, `rank_pos`,
`rank_le` and the generic-curve facts discharged (`frrZetaFacts_closed`). -/
theorem faltingsRRCorollary_of_R08_reducedReal (D : RR.Divisor C₀)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1)
    (hD : 0 < (I').pair D D)
    (R : FaltingsR08RealReducedInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P A D :=
  faltingsRRCorollary_of_R08_actualReal C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI
    omega_rel eOmega D
    (frrZetaFacts_closed C₀ hregular hdim (Classical.arbitrary (InfinitePlace K)).embedding
      hSmooth hGI) hDdeg hμ1 hD
    (R.toInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI
      (frrZetaFacts_closed C₀ hregular hdim (Classical.arbitrary (InfinitePlace K)).embedding
        hSmooth hGI) hDdeg)

/-! ### The Theorem-1 data `xSigmaT2Data`: the corrected `FaltingsR08XSigmaLevel` -/

local notation "dGw" w => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w) (A w)
  (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)

variable [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)]
  (ν : ∀ w : InfinitePlace K, ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve w.embedding → ℝ)
  (hν : ∀ w : InfinitePlace K, (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve w.embedding
    hSmooth (P w) (A w) (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
      hSmooth hGI)).IsSystem (ν w))

/-- **The corrected level with the Theorem-1 data `xSigmaT2Data (ν w)`**: as
`FaltingsR08XSigmaLevel`, with `frame` into the real forms at real places and the place volumes
in `volume_ge`; no `ae_ne_zero` field (proved, `frrR08_xSigma_ae_ne_zero`). At a real place `b w`
is meant to be an `F_∞`-real orthonormal basis of `L(E w)`. -/
structure FaltingsR08XSigmaRealLevel (loss : ℝ) (D : RR.Divisor C₀) (n : ℕ) where
  E : ∀ w : InfinitePlace K, ComplexFibreAnalyticDivisor C₀ w.embedding
  hΩ : ∀ w : InfinitePlace K, finrank ℂ ((dGw w).Ω (E w)) = 0
  b : ∀ w : InfinitePlace K, Basis (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)) ℂ ((dGw w).L (E w))
  hmem : ∀ (w : InfinitePlace K) (j : Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)), MemLp (xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val) 2
    (faltingsRRCorMeasure C hSmooth P A w)
  hON : ∀ w : InfinitePlace K, FaltingsT2Orthonormal (faltingsRRCorMeasure C hSmooth P A w) fun j =>
    xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val
  frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 →ₗ[ℝ]
    FrrR08RealTarget K (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)
  volume_ge : ∏ w, ENNReal.ofReal (frrR08PlaceVolume (μ := faltingsRRCorMeasure C hSmooth P A)
      (G := faltingsRRCorGreen C hSmooth P A hGI) w
      (xSigmaT2Data C₀ w.embedding hSmooth (P w) (A w)
        (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (ν w) (hν w) (E w) (hΩ w)
        (b w) (hmem w) (hON w))) ≤
    ENNReal.ofReal (Real.exp (loss * (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 : ℝ))) *
      frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n
        (frame ⁻¹' closedBall 0 1)
  section_divisor : ∀ x ∈ frrR08ActualH0Lattice C hregular hdim D n, x ≠ 0 →
    (∀ w : InfinitePlace K, (∫ y, Real.log ‖∑ j, frrR08RealCoeff (frame x) w j *
      xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
        (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val y‖
      ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 0) →
    ∃ f : C.X.functionFieldˣ, FaltingsArakelovPositive (n • D +
      RR.arakelovPrincipal C₀ hregular hSmooth P A f)

/-- The Theorem-1 data of a `FaltingsR08XSigmaRealLevel`. -/
def FaltingsR08XSigmaRealLevel.data {loss : ℝ} {D : RR.Divisor C₀} {n : ℕ}
    (L : FaltingsR08XSigmaRealLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν loss D n)
    (w : InfinitePlace K) :
    FaltingsT2VolumeData (faltingsRRCorMeasure C hSmooth P A w)
      (faltingsRRCorGreen C hSmooth P A hGI w) (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) :=
  xSigmaT2Data C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (ν w) (hν w) (L.E w) (L.hΩ w)
    (L.b w) (L.hmem w) (L.hON w)

/-- The corrected level of the chain from a `FaltingsR08XSigmaRealLevel` (`ae_ne_zero` proved). -/
def FaltingsR08XSigmaRealLevel.toLevel {loss : ℝ} {D : RR.Divisor C₀} {n : ℕ}
    (L : FaltingsR08XSigmaRealLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν loss D n) :
    FaltingsR08RealLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI loss D n where
  data := L.data
  frame := L.frame
  volume_ge := L.volume_ge
  ae_ne_zero := frrR08_xSigma_ae_ne_zero C hregular hdim hSmooth P A hGI D n L.E L.b
  section_divisor := L.section_divisor

theorem FaltingsR08XSigmaRealLevel.v_ge {loss : ℝ} {D : RR.Divisor C₀} {n : ℕ}
    (L : FaltingsR08XSigmaRealLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν loss D n)
    {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ (w : InfinitePlace K) (E : ComplexFibreAnalyticDivisor C₀ w.embedding), finrank ℂ ((dGw w).L E) = 0 → finrank ℂ ((dGw w).Ω E) = 0 → c ≤ ν w E)
    (w : InfinitePlace K) (Q : Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) → ComplexRationalPoint C₀ w.embedding)
    (hQ : (faltingsT2EvalMatrix (L.toLevel.data w).φ Q).det ≠ 0) :
    c ^ 2 ≤ (L.toLevel.data w).v Q :=
  xSigma_star_v_lower C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (ν w) (hν w) (L.E w) (L.hΩ w)
    (L.b w) (L.hmem w) (L.hON w) hc (hlow w) Q hQ

include omega_rel eOmega in
/-- **The Corollary to Theorem 3, corrected at real places, reduced to the Theorem-1 system**
(any number field `K`): `deg`, `rank_pos`, `rank_le`, (★), `vLower`/`v_ge` and `ae_ne_zero` are
discharged. Remaining level inputs (fields of `FaltingsR08XSigmaRealLevel`): the analytic divisor
and orthonormal basis, `frame` (into the real forms at real places), the corrected `volume_ge`,
`section_divisor`. -/
theorem faltingsRRCorollary_of_R08_xSigmaReal (D : RR.Divisor C₀)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1)
    (hD : 0 < (I').pair D D)
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ (w : InfinitePlace K) (E : ComplexFibreAnalyticDivisor C₀ w.embedding), finrank ℂ ((dGw w).L E) = 0 → finrank ℂ ((dGw w).Ω E) = 0 → c ≤ ν w E)
    (start : ℕ) (loss : ℝ)
    (level : ∀ n : ℕ, start ≤ n →
      FaltingsR08XSigmaRealLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν loss D n) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P A D :=
  faltingsRRCorollary_of_R08_reducedReal C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI omega_rel
    eOmega D hDdeg hμ1 hD
    { start := start
      loss := loss
      level := fun n hn => (level n hn).toLevel
      vLower := c ^ 2
      vLower_pos := pow_pos hc 2
      v_ge := fun n hn w Q hQ => (level n hn).v_ge C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI
        ν hν hc.le hlow w Q hQ }

/-- **The corrected level in `hmap` form**: as `FaltingsR08XSigmaRealLevel`, with the corrected
frame-Jacobian identity `hmap` (`κ > 0`, natural value `κ = 2^{r₂}`) instead of `volume_ge`. -/
structure FaltingsR08XSigmaRealMapLevel (κ : ℝ) (D : RR.Divisor C₀) (n : ℕ) where
  E : ∀ w : InfinitePlace K, ComplexFibreAnalyticDivisor C₀ w.embedding
  hΩ : ∀ w : InfinitePlace K, finrank ℂ ((dGw w).Ω (E w)) = 0
  b : ∀ w : InfinitePlace K, Basis (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)) ℂ ((dGw w).L (E w))
  hmem : ∀ (w : InfinitePlace K) (j : Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)), MemLp (xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val) 2
    (faltingsRRCorMeasure C hSmooth P A w)
  hON : ∀ w : InfinitePlace K, FaltingsT2Orthonormal (faltingsRRCorMeasure C hSmooth P A w) fun j =>
    xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val
  frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 →ₗ[ℝ]
    FrrR08RealTarget K (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)
  /-- **The corrected `hmap`** (T1-N at real and complex places). -/
  hmap : Measure.map frame
      (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n) =
    ENNReal.ofReal (κ ^ originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) •
      frrR08RealProductMeasure (μ := faltingsRRCorMeasure C hSmooth P A)
        (G := faltingsRRCorGreen C hSmooth P A hGI) fun w =>
        xSigmaT2Data C₀ w.embedding hSmooth (P w) (A w)
          (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (ν w) (hν w) (E w) (hΩ w)
          (b w) (hmem w) (hON w)
  section_divisor : ∀ x ∈ frrR08ActualH0Lattice C hregular hdim D n, x ≠ 0 →
    (∀ w : InfinitePlace K, (∫ y, Real.log ‖∑ j, frrR08RealCoeff (frame x) w j *
      xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
        (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val y‖
      ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 0) →
    ∃ f : C.X.functionFieldˣ, FaltingsArakelovPositive (n • D +
      RR.arakelovPrincipal C₀ hregular hSmooth P A f)

/-- The `hmap` form gives the `volume_ge` form with `loss = −log κ`. -/
def FaltingsR08XSigmaRealMapLevel.toRealLevel {κ : ℝ} (hκ : 0 < κ) {D : RR.Divisor C₀} {n : ℕ}
    (L : FaltingsR08XSigmaRealMapLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν κ D n) :
    FaltingsR08XSigmaRealLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν
      (-Real.log κ) D n where
  E := L.E
  hΩ := L.hΩ
  b := L.b
  hmem := L.hmem
  hON := L.hON
  frame := L.frame
  volume_ge := frrR08_real_volume_ge_of_map _ (fun w => faltingsRRCorGreen_pos C hSmooth P A hGI w)
    _ L.frame hκ L.hmap
  section_divisor := L.section_divisor

include omega_rel eOmega in
/-- **The Corollary to Theorem 3 from the corrected `hmap`** (any number field `K`; for `K` with a
real place the old `hmap` is false, `frrR08_hmap_false_of_isReal`, while the corrected one is
satisfiable, `frrR08_exists_frame_hmapReal`). -/
theorem faltingsRRCorollary_of_R08_xSigmaReal_map (D : RR.Divisor C₀)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1)
    (hD : 0 < (I').pair D D)
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ (w : InfinitePlace K) (E : ComplexFibreAnalyticDivisor C₀ w.embedding), finrank ℂ ((dGw w).L E) = 0 → finrank ℂ ((dGw w).Ω E) = 0 → c ≤ ν w E)
    {κ : ℝ} (hκ : 0 < κ) (start : ℕ)
    (level : ∀ n : ℕ, start ≤ n →
      FaltingsR08XSigmaRealMapLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν κ D n) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P A D :=
  faltingsRRCorollary_of_R08_xSigmaReal C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI omega_rel
    eOmega ν hν D hDdeg hμ1 hD hc hlow start (-Real.log κ)
    fun n hn => (level n hn).toRealLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν hκ

end RealCorollary
end ArithCoh.Faltings.R08

#print axioms ArithCoh.Faltings.Theorem2.faltingsT2_sqrt_volume_le_realVolume
#print axioms ArithCoh.Faltings.R08.frrR08RealTarget_finrank
#print axioms ArithCoh.Faltings.R08.frrR08RealProductMeasure_closedBall
#print axioms ArithCoh.Faltings.R08.frrR08_real_volume_ge_of_map
#print axioms ArithCoh.Faltings.R08.frrR08_exists_linearEquiv_map_eq
#print axioms ArithCoh.Faltings.R08.frrR08_finrank_realTarget_eq
#print axioms ArithCoh.Faltings.R08.frrR08_exists_frame_hmapReal
#print axioms ArithCoh.Faltings.R08.FaltingsR08RealLevel.ofMap
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_of_R08_actualReal
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_of_R08_reducedReal
#print axioms ArithCoh.Faltings.R08.FaltingsR08XSigmaRealLevel.toLevel
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_of_R08_xSigmaReal
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_of_R08_xSigmaReal_map
