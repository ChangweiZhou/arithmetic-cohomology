module

public import RequestProject.Jorgenson.Degeneration.PairZeroFay

/-!
# Differentials `g(z) dz` on the fixed exterior of the P¹ base

* `coordDifferential S F φ A hA hφF hφd hFA g hg`: on any finite holomorphic atlas `S`, a
  global coordinate `F : M → A` read in chart `i` as `φ i` (`φ i ∘ chart i = F`) and a function
  `g` holomorphic on the open set `A` give the actual differential `g(F) dF`, with coefficient
  `deriv (φ i) u * g (φ i u)` in chart `i` (covector law by the chain rule);
* `extP1`: the restricted atlas `openAtlas tateP1Atlas tateBase.exterior`;
* `p1Coord i`: the affine coordinate `z` read in chart `i` of `tateP1Atlas`
  (`u / σ` in the `chartN` charts, `σ / u` in the `chartS` charts);
* `p1Diff g hg`: the differential `g(z) dz` on the fixed exterior `1/8 < |z| < 8`, for `g`
  holomorphic on the annulus `p1Ann`;
* the explicit coefficients in the marked charts `z₁ = 2z` (`tateE1`) and `z₂ = 2/z` (`tateE2`).
-/

@[expose] public noncomputable section

open Set Topology Filter
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

/-! ### A coordinate differential on a finite holomorphic atlas -/

section Generic

variable {M : Type*} [TopologicalSpace M] (S : FiniteHolAtlas M) (F : M → ℂ)
  (φ : S.ι → ℂ → ℂ) (A : Set ℂ) (hA : IsOpen A)
  (hφF : ∀ i x, x ∈ (S.chart i).source → φ i (S.chart i x) = F x)
  (hφd : ∀ i, DifferentiableOn ℂ (φ i) (S.chart i).target)
  (hFA : ∀ x, F x ∈ A)

include hφF in
theorem coord_target {i : S.ι} {u : ℂ} (hu : u ∈ (S.chart i).target) :
    φ i u = F ((S.chart i).symm u) := by
  have h := hφF i _ ((S.chart i).map_target hu)
  rwa [(S.chart i).right_inv hu] at h

/-- **The coordinate differential `g(F) dF`.** -/
def coordDifferential (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g A) : Differential S ℂ := by
  refine ⟨fun i u => deriv (φ i) u * g (φ i u), ?_, ?_⟩
  · intro i
    refine ((hφd i).deriv (S.chart i).open_target).mul (hg.comp (hφd i) ?_)
    intro u hu
    rw [coord_target S F φ hφF hu]
    exact hFA _
  · intro i j z hz
    set T := transition S.chart i j
    have hzi : z ∈ (S.chart i).target := hz.1
    have hzj : (S.chart i).symm z ∈ (S.chart j).source := hz.2
    have hTt : T z ∈ (S.chart j).target := (S.chart j).map_source hzj
    have hev : φ i =ᶠ[𝓝 z] φ j ∘ T := by
      filter_upwards [T.open_source.mem_nhds hz] with v hv
      have hvi : v ∈ (S.chart i).target := hv.1
      have hvj : (S.chart i).symm v ∈ (S.chart j).source := hv.2
      change φ i v = φ j ((S.chart j) ((S.chart i).symm v))
      rw [hφF j _ hvj, coord_target S F φ hφF hvi]
    have hT := transition_hasDerivAt S.chart S.holo i j hz
    have hφj : DifferentiableAt ℂ (φ j) (T z) :=
      ((hφd j) _ hTt).differentiableAt ((S.chart j).open_target.mem_nhds hTt)
    have hd : deriv (φ i) z = deriv (φ j) (T z) * deriv T z := by
      rw [hev.deriv_eq]
      exact (hφj.hasDerivAt.comp z hT).deriv
    change deriv (φ i) z * g (φ i z) = deriv T z • (deriv (φ j) (T z) * g (φ j (T z)))
    rw [hd, hev.self_of_nhds, smul_eq_mul]
    simp only [Function.comp_apply]
    ring

@[simp] theorem coefficient_coordDifferential (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g A)
    (i : S.ι) (u : ℂ) :
    coefficient (coordDifferential S F φ A hφF hφd hFA g hg) i u = deriv (φ i) u * g (φ i u) :=
  rfl

end Generic

/-! ### The affine coordinate on the exterior of the P¹ base -/

/-- The restricted atlas of the fixed exterior. -/
abbrev extP1 : FiniteHolAtlas tateBase.exterior :=
  openAtlas tateP1Atlas tateBase.exterior tateBase.exterior_nonempty

/-- The exterior annulus `1/8 < |z| < 8`. -/
def p1Ann : Set ℂ := {z | 1 / 8 < ‖z‖ ∧ ‖z‖ < 8}

theorem isOpen_p1Ann : IsOpen p1Ann :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem extCoord_mem_p1Ann (x : tateBase.exterior) : extCoord x ∈ p1Ann := extCoord_bounds x

/-- The affine coordinate `z` read in chart `(s, k)`. -/
def p1Coord : Bool × Bool → ℂ → ℂ
  | (false, k) => fun u => (chartSigma k)⁻¹ * u
  | (true, k) => fun u => chartSigma k * u⁻¹

theorem extP1_chart_apply (i : Bool × Bool) (x : tateBase.exterior) :
    extP1.chart i x = tateP1Chart i (x : ProjLine) := rfl

theorem p1Coord_chart (i : extP1.ι) (x : tateBase.exterior) (_hx : x ∈ (extP1.chart i).source) :
    p1Coord i (extP1.chart i x) = extCoord x := by
  obtain ⟨z, hz, -⟩ := exists_coe_of_mem_exterior x
  have hz0 : z ≠ 0 := by
    have := extCoord_ne_zero x
    rwa [extCoord, hz, chartN_coe] at this
  have hext : extCoord x = z := by rw [extCoord, hz, chartN_coe]
  rw [extP1_chart_apply, hz, tateP1Chart_apply, hext]
  obtain ⟨s, k⟩ := i
  have hσ := chartSigma_ne_zero k
  cases s
  · change (chartSigma k)⁻¹ * (chartSigma k * chartN (z : ProjLine)) = z
    rw [chartN_coe]; field_simp
  · change chartSigma k * (chartSigma k * chartS (z : ProjLine))⁻¹ = z
    rw [chartS_coe hz0]; field_simp

theorem p1Coord_target {i : extP1.ι} {u : ℂ} (hu : u ∈ (extP1.chart i).target) :
    p1Coord i u = extCoord ((extP1.chart i).symm u) :=
  coord_target extP1 extCoord p1Coord p1Coord_chart hu

theorem p1Coord_differentiableOn (i : extP1.ι) :
    DifferentiableOn ℂ (p1Coord i) (extP1.chart i).target := by
  intro u hu
  obtain ⟨s, k⟩ := i
  cases s
  · exact ((differentiableAt_id.const_mul _)).differentiableWithinAt
  · have hu0 : u ≠ 0 := by
      intro h0
      have h := p1Coord_target hu
      have hne := extCoord_ne_zero ((extP1.chart (true, k)).symm u)
      rw [← h, h0] at hne
      exact hne (by simp [p1Coord])
    exact ((differentiableAt_inv hu0).const_mul _).differentiableWithinAt

/-- **The differential `g(z) dz` on the fixed exterior** of the P¹ base. -/
def p1Diff (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g p1Ann) : Differential extP1 ℂ :=
  coordDifferential extP1 extCoord p1Coord p1Ann p1Coord_chart p1Coord_differentiableOn
    extCoord_mem_p1Ann g hg

theorem coefficient_p1Diff (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g p1Ann) (i : extP1.ι)
    (u : ℂ) : coefficient (p1Diff g hg) i u = deriv (p1Coord i) u * g (p1Coord i u) := rfl

/-! ### The marked charts -/

theorem p1Coord_e1 (u : ℂ) : p1Coord tateE1 u = 2⁻¹ * u := by
  simp [p1Coord, chartSigma]

theorem p1Coord_e2 (u : ℂ) : p1Coord tateE2 u = 2 * u⁻¹ := by
  simp [p1Coord, chartSigma]

theorem deriv_p1Coord_e1 (u : ℂ) : deriv (p1Coord tateE1) u = 2⁻¹ := by
  have : p1Coord tateE1 = fun u => 2⁻¹ * u := funext p1Coord_e1
  rw [this]
  simpa using ((hasDerivAt_id u).const_mul (2⁻¹ : ℂ)).deriv

theorem deriv_p1Coord_e2 {u : ℂ} (hu : u ≠ 0) : deriv (p1Coord tateE2) u = -2 / u ^ 2 := by
  have : p1Coord tateE2 = fun u => 2 * u⁻¹ := funext p1Coord_e2
  rw [this, ((hasDerivAt_inv hu).const_mul (2 : ℂ)).deriv]
  ring

/-- The coefficient of `g(z) dz` in the first marked chart `z₁ = 2z`: `g(z₁/2)/2`. -/
theorem coefficient_p1Diff_e1 (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g p1Ann) (u : ℂ) :
    coefficient (p1Diff g hg) tateE1 u = 2⁻¹ * g (2⁻¹ * u) := by
  rw [coefficient_p1Diff, deriv_p1Coord_e1, p1Coord_e1]

/-- The coefficient of `g(z) dz` in the second marked chart `z₂ = 2/z`: `-2 z₂⁻² g(2/z₂)`. -/
theorem coefficient_p1Diff_e2 (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g p1Ann) {u : ℂ}
    (hu : u ≠ 0) :
    coefficient (p1Diff g hg) tateE2 u = -2 / u ^ 2 * g (2 * u⁻¹) := by
  rw [coefficient_p1Diff, deriv_p1Coord_e2 hu, p1Coord_e2]

end ArithCoh.Jorgenson.Degeneration.PairZero
