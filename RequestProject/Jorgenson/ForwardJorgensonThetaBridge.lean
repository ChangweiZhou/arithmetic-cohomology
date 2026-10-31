module

public import RequestProject.Theta.Core.Statements
public import RequestProject.Theta.Analytic.Characteristic
public import RequestProject.Theta.Surface.Bilinear
public import RequestProject.Jorgenson.Degeneration.GeometricPairOneNode
public import RequestProject.Jorgenson.Surface.ZeroModeInvariance

/-!
# Bridge to the classical theta package (`ArithCoh.Theta`, T0/T1 of the Faltings/FRR session)

The theta package `RequestProject/Theta/**` (vendored byte-identically from
`origin/claude/gifted-allen-66nogn`) states the classical inputs C5 as named `Prop`s on a
`FiniteHolAtlas`: `RiemannBilinear`, `GenusEqMarkingCard`, `SpinData`, `IsSpinCharacteristic`,
`SpinThetaVanishing`. This file connects them to the hypotheses our files carry.

1. **θ.** `riemannTheta_zero_eq_jorgenson`: their `riemannTheta Ω 0` is our
   `ArithCoh.Jorgenson.Theta.riemannTheta Ω`.
2. **Genus.** `thetaGenus : GeometricSurface → ℕ` is `ArithCoh.Theta.genus` of the surface's atlas;
   `GeometricOneNodePair.toThetaOneNodePair` is `toOneNodePair` with `genus := thetaGenus`.
3. **C5 as consequences of their Props.**
   * `quad_imMat_pos_of_isSiegel`, `hpos_of_riemannBilinear`, `hpos_of_genusEqMarkingCard`:
     the `hpos` hypotheses of `toOneNodePair` (the last one unconditionally on the marking, via
     their proved `riemannBilinear_of_card`);
   * `thetaNormSq_pos_of_isSiegel`, `htheta_of_spinThetaVanishing`: the `htheta` hypotheses;
   * `genusData_of_genusEqMarkingCard`: `GenusData` for `thetaGenus`;
   * `baseSpinNoHarmonic_of_spinThetaVanishing`: `CitedInputs.BaseSpinNoHarmonic`.
4. **h⁰.** `spinCocycle Q : LineCocycle S` is the spin line of our `SpinAtlas` as their line
   cocycle (`spinCocycle_toLineAtlas : … = spinLineAtlas Q` is `rfl`), and it carries their
   `SpinData` (with `h ≡ 1`, from `SpinAtlas.square`). `LineAtlas.h0_eq_finrank_holomorphicSections`:
   their junk-free `LineAtlas.h0` equals the dimension of our smooth `ker ∂̄`
   (`complexFibreHolomorphicSections`), so `zeroModeCard_eq_h0` and
   `baseSpinNoHarmonic_iff_h0_eq_zero`.

What stays a hypothesis: the identification `hΩ` of Codex's Fay period matrix
`P.oldPeriodMatrix` with their `periodMatrix S m` for a marking `m`; the marking itself; and
that the spin characteristic of `Q` with respect to `m` is `0` (matching `ZeroBaseCharacteristic`).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.ThetaBridge

/-! ### 1. The two theta functions -/

section ThetaFunction

variable {ι : Type*} [Fintype ι]

/-- **Bridge (i).** The theta package's `θ(z, Ω)` at `z = 0` is our `θ(0, Ω)`. -/
theorem riemannTheta_zero_eq_jorgenson (Ω : Matrix ι ι ℂ) :
    ArithCoh.Theta.riemannTheta Ω 0 = ArithCoh.Jorgenson.Theta.riemannTheta Ω := by
  unfold ArithCoh.Theta.riemannTheta ArithCoh.Jorgenson.Theta.riemannTheta
  refine tsum_congr fun n => ?_
  simp [ArithCoh.Theta.thetaTerm, ArithCoh.Jorgenson.Theta.thetaTerm]

/-- The half characteristic `0` gives our `θ(0, Ω)`. -/
theorem halfChar_zero_theta_eq_jorgenson (Ω : Matrix ι ι ℂ) :
    (0 : ArithCoh.Theta.HalfChar ι).theta Ω 0 = ArithCoh.Jorgenson.Theta.riemannTheta Ω := by
  rw [ArithCoh.Theta.HalfChar.theta_zero, riemannTheta_zero_eq_jorgenson]

/-- `Im Ω` positive definite (Siegel) gives our positivity hypothesis `hpos`. -/
theorem quad_imMat_pos_of_isSiegel {Ω : Matrix ι ι ℂ} (h : ArithCoh.Theta.IsSiegel Ω) :
    ∀ x : ι → ℝ, x ≠ 0 → 0 < ArithCoh.Jorgenson.Theta.quad (ArithCoh.Jorgenson.Theta.imMat Ω) x := by
  intro x hx
  have h2 := (Matrix.posDef_iff_dotProduct_mulVec.mp h.2).2 hx
  convert h2 using 1
  simp only [ArithCoh.Jorgenson.Theta.quad, ArithCoh.Jorgenson.Theta.imMat, star_trivial,
    dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Siegel `Ω` with `θ(0, Ω) ≠ 0` gives our hypothesis `htheta : 0 < ‖θ‖²(0, Ω)`. -/
theorem thetaNormSq_pos_of_isSiegel [DecidableEq ι] {Ω : Matrix ι ι ℂ} (h : ArithCoh.Theta.IsSiegel Ω)
    (hθ : ArithCoh.Theta.riemannTheta Ω 0 ≠ 0) :
    0 < ArithCoh.Jorgenson.Theta.thetaNormSq Ω := by
  classical
  have hdet : 0 < (ArithCoh.Jorgenson.Theta.imMat Ω).det := h.2.det_pos
  rw [riemannTheta_zero_eq_jorgenson] at hθ
  unfold ArithCoh.Jorgenson.Theta.thetaNormSq
  exact mul_pos (Real.sqrt_pos.mpr hdet) (pow_pos (norm_pos_iff.mpr hθ) 2)

end ThetaFunction

/-! ### 3. C5 positivity and θ ≠ 0 from the theta package's Props -/

section Marking

variable {M : Type} [TopologicalSpace M] (S : FiniteHolAtlas M)
  {κ : Type} [Fintype κ] [DecidableEq κ] (m : ArithCoh.Theta.SymplecticMarking S κ)

/-- **`hpos` from `RiemannBilinear`.** -/
theorem hpos_of_riemannBilinear (h : ArithCoh.Theta.RiemannBilinear S m) {Ω : Matrix κ κ ℂ}
    (hΩ : Ω = ArithCoh.Theta.periodMatrix S m) :
    ∀ x : κ → ℝ, x ≠ 0 → 0 < ArithCoh.Jorgenson.Theta.quad (ArithCoh.Jorgenson.Theta.imMat Ω) x :=
  hΩ ▸ quad_imMat_pos_of_isSiegel h.isSiegel

/-- **`hpos` from `GenusEqMarkingCard`** (compact Hausdorff), via their proved
`riemannBilinear_of_card`. -/
theorem hpos_of_genusEqMarkingCard [CompactSpace M] [T2Space M]
    (h : ArithCoh.Theta.GenusEqMarkingCard S m) {Ω : Matrix κ κ ℂ}
    (hΩ : Ω = ArithCoh.Theta.periodMatrix S m) :
    ∀ x : κ → ℝ, x ≠ 0 → 0 < ArithCoh.Jorgenson.Theta.quad (ArithCoh.Jorgenson.Theta.imMat Ω) x :=
  hpos_of_riemannBilinear S m (ArithCoh.Theta.riemannBilinear_of_card m h) hΩ

/-- **`htheta` from `SpinThetaVanishing`**: if the spin structure `c` has characteristic `0`
with respect to `m` and `h⁰(c) = 0`, then `‖θ‖²(0, Ω) > 0`. -/
theorem htheta_of_spinThetaVanishing (hRB : ArithCoh.Theta.RiemannBilinear S m)
    (c : ArithCoh.Theta.LineCocycle S) (hc : ArithCoh.Theta.SpinData S c)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m c hc)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m c hc 0) (h0 : c.h0 = 0)
    {Ω : Matrix κ κ ℂ} (hΩ : Ω = ArithCoh.Theta.periodMatrix S m) :
    0 < ArithCoh.Jorgenson.Theta.thetaNormSq Ω := by
  have hθ := (hV 0 hε).mp h0
  rw [ArithCoh.Theta.HalfChar.theta_zero] at hθ
  subst hΩ
  exact thetaNormSq_pos_of_isSiegel hRB.isSiegel hθ

end Marking

/-! ### 4. The spin line as a line cocycle, and h⁰ -/

section Spin

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] {S : FiniteHolAtlas M}

/-- Our spin line (`spinLineAtlas Q`) as the theta package's `LineCocycle`. -/
def spinCocycle (Q : SpinAtlas S) : ArithCoh.Theta.LineCocycle S where
  coeff := (spinLineAtlas Q).coeff
  coeff_zero := (spinLineAtlas Q).coeff_zero
  coeff_analytic := (spinLineAtlas Q).coeff_analytic
  coeff_self := (spinLineAtlas Q).coeff_self
  coeff_comp := (spinLineAtlas Q).coeff_comp

theorem spinCocycle_toLineAtlas (Q : SpinAtlas S) :
    (spinCocycle Q).toLineAtlas = spinLineAtlas Q := rfl

theorem spinCocycle_h0 (Q : SpinAtlas S) : (spinCocycle Q).h0 = (spinLineAtlas Q).h0 := rfl

/-- **The spin line is a spin structure in the theta package's sense** (`L ⊗ L ≅ K` with
`h ≡ 1`): this is `SpinAtlas.square`. -/
theorem spinData_spinCocycle (Q : SpinAtlas S) : ArithCoh.Theta.SpinData S (spinCocycle Q) := by
  refine ⟨fun _ _ => 1, fun i => ⟨differentiableOn_const 1, fun _ _ => one_ne_zero⟩,
    fun i j z hz => ?_⟩
  change 1 * spinLineCoeff Q i j z ^ 2 = (ArithCoh.Theta.canonicalCocycle S).coeff i j z * 1
  rw [spinLineCoeff_of_mem Q i j hz, ArithCoh.Theta.canonicalCocycle_coeff_of_mem S hz,
    Q.square j i ((S.chart i).symm z) ⟨hz.2, (S.chart i).map_target hz.1⟩, (S.chart i).right_inv hz.1]
  ring

end Spin

section H0

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

theorem mem_openTop_target {i : 𝔛.ι} {z : ℂ} (hz : z ∈ (𝔛.chart i).target) :
    z ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target :=
  ⟨hz, trivial⟩

theorem openTop_target_subset (i : 𝔛.ι) :
    (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target ⊆ (𝔛.chart i).target :=
  fun _ hz => hz.1

/-- A junk-free holomorphic section as a smooth section on the top open. -/
def holSectionToSmooth (t : 𝔛.holSections) : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  ⟨fun i z => t.1 i z.1, by
    refine ⟨fun i => ⟨t.1 i, ?_, fun _ => rfl⟩, fun i j z hz => ?_⟩
    · have hd : DifferentiableOn ℂ (t.1 i) (𝔛.chart i).target := t.2.1 i
      exact ((hd.contDiffOn (𝔛.chart i).open_target).restrict_scalars ℝ).mono
        (openTop_target_subset 𝔛 i)
    · exact t.2.2.2 i j z ⟨hz.1.1, hz.2.1⟩⟩

theorem holSectionToSmooth_mem (t : 𝔛.holSections) :
    holSectionToSmooth 𝔛 t ∈ complexFibreHolomorphicSections 𝔛 := by
  change complexFibreOpenLineDbar 𝔛 ⊤ (holSectionToSmooth 𝔛 t) = 0
  apply Subtype.ext
  funext i z
  rw [complexFibreOpenLineDbar_apply 𝔛 ⊤ _ i z.1 z.2,
    complexFibreOpenLineZeroRepresentative_localDbarForm_eq 𝔛 ⊤ _ i (t.1 i) z.1
      (fun _ => rfl) z.2]
  have hd : DifferentiableOn ℂ (t.1 i) (𝔛.chart i).target := t.2.1 i
  have hz : z.1 ∈ (𝔛.chart i).target := z.2.1
  have hdc : DifferentiableAt ℂ (t.1 i) z.1 :=
    hd.differentiableAt ((𝔛.chart i).open_target.mem_nhds hz)
  exact (localDbarForm_eq_zero_iff_differentiableAt (hdc.restrictScalars ℝ)).mpr hdc

/-- The comparison map: junk-free holomorphic sections → smooth `ker ∂̄`. -/
def holSectionsToHolomorphic : 𝔛.holSections →ₗ[ℂ] complexFibreHolomorphicSections 𝔛 where
  toFun t := ⟨holSectionToSmooth 𝔛 t, holSectionToSmooth_mem 𝔛 t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem holSectionsToHolomorphic_injective :
    Function.Injective (holSectionsToHolomorphic 𝔛) := by
  intro t s hts
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (𝔛.chart i).target
  · have h := congrArg (fun u : complexFibreHolomorphicSections 𝔛 =>
      u.1.1 i ⟨z, mem_openTop_target 𝔛 hz⟩) hts
    exact h
  · rw [t.2.2.1 i z hz, s.2.2.1 i z hz]

theorem holSectionsToHolomorphic_surjective :
    Function.Surjective (holSectionsToHolomorphic 𝔛) := by
  classical
  intro f
  let t : 𝔛.ι → ℂ → ℂ := fun i z =>
    if hz : z ∈ (𝔛.chart i).target then f.1.1 i ⟨z, mem_openTop_target 𝔛 hz⟩ else 0
  have hrep : ∀ i, ∀ z (hz : z ∈ (𝔛.chart i).target),
      t i z = complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f.1 i z := by
    intro i z hz
    simp only [t, dif_pos hz]
    exact ((complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f.1 i).2
      ⟨z, mem_openTop_target 𝔛 hz⟩).symm
  have hker : complexFibreOpenLineDbar 𝔛 ⊤ f.1 = 0 := f.2
  have ht : t ∈ 𝔛.holSections := by
    refine ⟨fun i => ?_, fun i z hz => dif_neg hz, fun i j z hz => ?_⟩
    · intro z hz
      have hzt := mem_openTop_target 𝔛 hz
      have hc : ContDiffAt ℝ ∞ (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f.1 i) z :=
        complexFibreOpenLineZeroRepresentative_contDiffAt 𝔛 ⊤ f.1 i z hzt
      have hR : DifferentiableAt ℝ (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f.1 i) z :=
        hc.differentiableAt (by simp)
      have h0 : localDbarForm (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f.1 i) z = 0 := by
        rw [← complexFibreOpenLineDbar_apply 𝔛 ⊤ f.1 i z hzt, hker]
        rfl
      have hC := (localDbarForm_eq_zero_iff_differentiableAt hR).mp h0
      refine (hC.differentiableWithinAt).congr (fun w hw => hrep i w hw) (hrep i z hz)
    · have hzi : z ∈ (𝔛.chart i).target := hz.1
      have hzj : transition 𝔛.chart i j z ∈ (𝔛.chart j).target := (𝔛.chart j).map_source hz.2
      have hz' : z ∈ ((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
          (complexFibreOpenLineFrameChart 𝔛 ⊤ j)).source :=
        ⟨mem_openTop_target 𝔛 hzi, ⟨hz.2, trivial⟩⟩
      simp only [t, dif_pos hzi, dif_pos hzj]
      exact f.1.2.2 i j z hz'
  refine ⟨⟨t, ht⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext i z
  change t i z.1 = f.1.1 i z
  exact dif_pos (openTop_target_subset 𝔛 i z.2)

/-- **Bridge (iv).** The junk-free holomorphic sections of the theta package are linearly
equivalent to our smooth `ker ∂̄`. -/
def holSectionsEquivHolomorphic : 𝔛.holSections ≃ₗ[ℂ] complexFibreHolomorphicSections 𝔛 :=
  LinearEquiv.ofBijective (holSectionsToHolomorphic 𝔛)
    ⟨holSectionsToHolomorphic_injective 𝔛, holSectionsToHolomorphic_surjective 𝔛⟩

/-- **Bridge (iv), finrank form.** `LineAtlas.h0 = finrank (complexFibreHolomorphicSections)`. -/
theorem h0_eq_finrank_holomorphicSections :
    𝔛.h0 = Module.finrank ℂ (complexFibreHolomorphicSections 𝔛) :=
  (holSectionsEquivHolomorphic 𝔛).finrank_eq

/-- The zero-mode count of the AtlasPort Laplacian is the theta package's `h⁰`. -/
theorem zeroModeCard_eq_h0 (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) :
    Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) = 𝔛.h0 := by
  rw [zeroModeCard_eq_finrank_holomorphic, h0_eq_finrank_holomorphicSections]

/-- No zero modes iff `h⁰ = 0`. -/
theorem isEmpty_zeroIndex_iff_h0_eq_zero (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) :
    IsEmpty (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) ↔ 𝔛.h0 = 0 := by
  haveI : Finite (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) :=
    Finite.of_equiv _ (complexFibreIntegratedHeatZeroIndexEquivResolventOne 𝔛 P A H).symm
  rw [← zeroModeCard_eq_h0 𝔛 P A H, Finite.card_eq_zero_iff]

end H0

/-! ### `BaseSpinNoHarmonic` from `SpinThetaVanishing` -/

section BaseSpin

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (S : FiniteHolAtlas X) (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X))) (Q : SpinAtlas S)

/-- **h⁰(X′, S) = 0 in spectral form is the theta package's `h⁰ = 0`** for the spin cocycle. -/
theorem baseSpinNoHarmonic_iff_h0_eq_zero :
    CitedInputs.BaseSpinNoHarmonic S hcharts A Q ↔ (spinCocycle Q).h0 = 0 :=
  isEmpty_zeroIndex_iff_h0_eq_zero (spinLineAtlas Q) _ _ _

variable {κ : Type} [Fintype κ] [DecidableEq κ] (m : ArithCoh.Theta.SymplecticMarking S κ)

/-- **`BaseSpinNoHarmonic` from `SpinThetaVanishing`**: if `θ[ε](0, Ω) ≠ 0` for the spin
characteristic `ε` of `Q`, then the base spin Laplacian has no zero mode. -/
theorem baseSpinNoHarmonic_of_spinThetaVanishing
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (ε : ArithCoh.Theta.HalfChar κ)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε)
    (hθ : ε.theta (ArithCoh.Theta.periodMatrix S m) 0 ≠ 0) :
    CitedInputs.BaseSpinNoHarmonic S hcharts A Q :=
  (baseSpinNoHarmonic_iff_h0_eq_zero S hcharts A Q).mpr ((hV ε hε).mpr hθ)

/-- **`htheta` from `SpinThetaVanishing` and `BaseSpinNoHarmonic`** (spin characteristic `0`). -/
theorem htheta_of_baseSpinNoHarmonic
    (hcard : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) 0)
    (hS : CitedInputs.BaseSpinNoHarmonic S hcharts A Q)
    {Ω : Matrix κ κ ℂ} (hΩ : Ω = ArithCoh.Theta.periodMatrix S m) :
    0 < ArithCoh.Jorgenson.Theta.thetaNormSq Ω :=
  htheta_of_spinThetaVanishing S m (ArithCoh.Theta.riemannBilinear_of_card m hcard)
    (spinCocycle Q) (spinData_spinCocycle Q) hV hε
    ((baseSpinNoHarmonic_iff_h0_eq_zero S hcharts A Q).mp hS) hΩ

end BaseSpin

/-! ### 2. The genus of `GeometricSurface`, and the pair with `genus := thetaGenus` -/

open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Degeneration.Fay

/-- **Bridge (ii).** The genus of a `GeometricSurface`: the theta package's analytic genus
(`finrank` of junk-free holomorphic 1-forms) of its finite holomorphic atlas. -/
def thetaGenus (Y : GeometricSurface) : ℕ := ArithCoh.Theta.genus Y.atlas

theorem thetaGenus_def (Y : GeometricSurface) : thetaGenus Y = ArithCoh.Theta.genus Y.atlas := rfl

namespace GeometricOneNodePair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)
  {r₁ : ℝ} {hr₁ : 1 / 4 < r₁} {hr1₁ : r₁ < 1}
  {r₀ : ℝ} {hr₀ : 1 / 4 < r₀} {hr1₀ : r₀ < 1}
  (N₁ : NormalizedSeedCollection (ι := ι₁) p.B₁ p.S₁ p.e₁₁ p.e₂₁)
  (P₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁) (k₁ : ℕ)
  (N₀ : NormalizedSeedCollection (ι := ι₀) p.B₀ p.S₀ p.e₁₀ p.e₂₀)
  (P₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀) (k₀ : ℕ)

theorem thetaGenus_base₁ : thetaGenus (p.base₁ N₁ P₁) = ArithCoh.Theta.genus p.S₁ := rfl
theorem thetaGenus_base₀ : thetaGenus (p.base₀ N₀ P₀) = ArithCoh.Theta.genus p.S₀ := rfl

/-- **`GenusData` for `thetaGenus` from `GenusEqMarkingCard`**: markings of rank `ι₁` on the
genus-g₁ base and of rank `ι₁ ⊕ Unit` on (eventually all) genus-g₁ fibres, and the same for the
genus-g₀ member, give `GenusData` with `g₁ = card ι₁ + 1`, `g₀ = card ι₀ + 1`. -/
theorem genusData_of_genusEqMarkingCard
    (m₁ : ArithCoh.Theta.SymplecticMarking p.S₁ ι₁) (hm₁ : ArithCoh.Theta.GenusEqMarkingCard p.S₁ m₁)
    (m₀ : ArithCoh.Theta.SymplecticMarking p.S₀ ι₀) (hm₀ : ArithCoh.Theta.GenusEqMarkingCard p.S₀ m₀)
    (hF₁ : ∀ᶠ n in atTop, ∃ mF : ArithCoh.Theta.SymplecticMarking (p.fibre₁ N₁ P₁ k₁ n).atlas
      (ι₁ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF)
    (hF₀ : ∀ᶠ n in atTop, ∃ mF : ArithCoh.Theta.SymplecticMarking (p.fibre₀ N₀ P₀ k₀ n).atlas
      (ι₀ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF) :
    p.GenusData N₁ P₁ k₁ N₀ P₀ k₀ thetaGenus (Fintype.card ι₁ + 1) (Fintype.card ι₀ + 1) := by
  refine ⟨hF₁.mono fun n ⟨mF, hmF⟩ => ?_, hF₀.mono fun n ⟨mF, hmF⟩ => ?_, ?_, ?_⟩
  · rw [thetaGenus_def, show ArithCoh.Theta.genus _ = _ from hmF, Fintype.card_sum,
      Fintype.card_unit]
  · rw [thetaGenus_def, show ArithCoh.Theta.genus _ = _ from hmF, Fintype.card_sum,
      Fintype.card_unit]
  · rw [thetaGenus_base₁, show ArithCoh.Theta.genus _ = _ from hm₁]
  · rw [thetaGenus_base₀, show ArithCoh.Theta.genus _ = _ from hm₀]

/-- **`toOneNodePair` with `genus := thetaGenus`, with C5 discharged by the theta package's
Props.** Compared with `toOneNodePair`:
* `GenusData` comes from `GenusEqMarkingCard` of base and fibre markings;
* `hpos₁, hpos₀` come from `GenusEqMarkingCard` of the base markings (their proved
  `riemannBilinear_of_card`), once `P.oldPeriodMatrix = periodMatrix S m` (`hΩ₁, hΩ₀`);
* `htheta₁, htheta₀` come from `SpinThetaVanishing` for the spin cocycle of `Qᵢ`, spin
  characteristic `0` (`hε₁, hε₀`), and `BaseSpinNoHarmonic` (`hS₁, hS₀`), which is also the
  hypothesis of `c4_of_targetC4`. -/
def toThetaOneNodePair
    (m₁ : ArithCoh.Theta.SymplecticMarking p.S₁ ι₁) (hm₁ : ArithCoh.Theta.GenusEqMarkingCard p.S₁ m₁)
    (m₀ : ArithCoh.Theta.SymplecticMarking p.S₀ ι₀) (hm₀ : ArithCoh.Theta.GenusEqMarkingCard p.S₀ m₀)
    (hF₁ : ∀ᶠ n in atTop, ∃ mF : ArithCoh.Theta.SymplecticMarking (p.fibre₁ N₁ P₁ k₁ n).atlas
      (ι₁ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF)
    (hF₀ : ∀ᶠ n in atTop, ∃ mF : ArithCoh.Theta.SymplecticMarking (p.fibre₀ N₀ P₀ k₀ n).atlas
      (ι₀ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF)
    (hΩ₁ : P₁.oldPeriodMatrix = ArithCoh.Theta.periodMatrix p.S₁ m₁)
    (hΩ₀ : P₀.oldPeriodMatrix = ArithCoh.Theta.periodMatrix p.S₀ m₀)
    (hV₁ : ArithCoh.Theta.SpinThetaVanishing p.S₁ m₁ (spinCocycle p.Q₁) (spinData_spinCocycle p.Q₁))
    (hV₀ : ArithCoh.Theta.SpinThetaVanishing p.S₀ m₀ (spinCocycle p.Q₀) (spinData_spinCocycle p.Q₀))
    (hε₁ : ArithCoh.Theta.IsSpinCharacteristic p.S₁ m₁ (spinCocycle p.Q₁)
      (spinData_spinCocycle p.Q₁) 0)
    (hε₀ : ArithCoh.Theta.IsSpinCharacteristic p.S₀ m₀ (spinCocycle p.Q₀)
      (spinData_spinCocycle p.Q₀) 0)
    (hS₁ : CitedInputs.BaseSpinNoHarmonic p.S₁ p.hcharts₁ p.A₁ p.Q₁)
    (hS₀ : CitedInputs.BaseSpinNoHarmonic p.S₀ p.hcharts₀ p.A₀ p.Q₀)
    (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hchar : p.CharacteristicMatching) (hzero : p.ZeroBaseCharacteristic)
    (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift) :
    GenusLawCurves.OneNodePair thetaGenus GeometricSurface.J
      (Fintype.card ι₁ + 1) (Fintype.card ι₀ + 1) :=
  p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ thetaGenus _ _
    (genusData_of_genusEqMarkingCard p N₁ P₁ k₁ N₀ P₀ k₀ m₁ hm₁ m₀ hm₀ hF₁ hF₀) hτ₁ hτ₀
    (hpos_of_genusEqMarkingCard p.S₁ m₁ hm₁ hΩ₁)
    (htheta_of_baseSpinNoHarmonic p.S₁ p.hcharts₁ p.A₁ p.Q₁ m₁ hm₁ hV₁ hε₁ hS₁ hΩ₁)
    (hpos_of_genusEqMarkingCard p.S₀ m₀ hm₀ hΩ₀)
    (htheta_of_baseSpinNoHarmonic p.S₀ p.hcharts₀ p.A₀ p.Q₀ m₀ hm₀ hV₀ hε₀ hS₀ hΩ₀)
    hchar hzero hC3 hC4 hζO hζS

theorem toThetaOneNodePair_F₁
    (m₁ : ArithCoh.Theta.SymplecticMarking p.S₁ ι₁) (hm₁ : ArithCoh.Theta.GenusEqMarkingCard p.S₁ m₁)
    (m₀ : ArithCoh.Theta.SymplecticMarking p.S₀ ι₀) (hm₀ : ArithCoh.Theta.GenusEqMarkingCard p.S₀ m₀)
    (hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀ hε₁ hε₀ hS₁ hS₀ hτ₁ hτ₀ hchar hzero hC3 hC4 hζO hζS) :
    (toThetaOneNodePair p N₁ P₁ k₁ N₀ P₀ k₀ m₁ hm₁ m₀ hm₀ hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀ hε₁ hε₀
      hS₁ hS₀ hτ₁ hτ₀ hchar hzero hC3 hC4 hζO hζS).F₁ = p.fibre₁ N₁ P₁ k₁ := rfl

end GeometricOneNodePair

end ArithCoh.Jorgenson.ThetaBridge
