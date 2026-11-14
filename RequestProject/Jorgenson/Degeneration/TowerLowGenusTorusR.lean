module

public import RequestProject.Jorgenson.ForwardJorgensonM0v5

/-!
# Genus-one vanishing on the marked flat torus with reserved charts (`torusAtlasR`)

The genus-1 base of pair 1 of the route-D tower is the bottom level `torusLevel 1`: the flat torus
of height `towerB 1 = 3` on the **extended** atlas `torusAtlasR b hb d` (the six charts of
`torusBaseAtlas` plus `2d` reserved charts) with spin atlas `torusSpinR b hb d true true`. It is
*not* a `FlatTorusModel` (that predicate fixes the atlas `torusBaseAtlas`, whose index type has
fewer elements; see `TowerLowGenusAssembly.not_flatTorusModel_towerPairOne_base₀`), so this file
proves J = 0 for the analogous model on `torusAtlasR`, by the same route as
`FlatTorusModel.J_eq_zero`:

* `torusRFlat b hb d`: the flat metric `|dW|²` (weight `|scaleR i|²`);
* metric independence (`logRatioWeight`, `surfacePaperJ_metric_independent''`) from `h⁰(S) = 0`;
* atlas independence: the four flat charts `inl (inl k)` of `torusAtlasR` are *definitionally* the
  charts of `torusAtlas 0 b hb`, the restricted spin line is `spinLineAtlas (torusSpin 0 b hb ε δ)`
  (`torusR_spin_restrict_eq`), the flat metric has weight `1` there;
* the flat-torus value `flatTorus_J_unit`.

* **`TorusRModel X`** and **`TorusRModel.J_eq_zero`**.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerLowGenus

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Theta
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.PairZero
open ArithCoh.Jorgenson.Degeneration.PairTower
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardElliptic (originalEllipticTau)

variable (b : ℝ) (hb : 0 < b) (d : ℕ)

/-! ### The flat metric on `torusAtlasR` -/

include hb in
theorem normSq_scaleR_pos (i : IdxR d) : 0 < Complex.normSq (scaleR b d i) :=
  Complex.normSq_pos.mpr (scaleR_ne_zero b hb d i)

/-- The flat metric `|dW|²` on `torusAtlasR`: weight `|scaleR i|²` in chart `i`. -/
def torusRFlat : AtlasMetric (torusAtlasR b hb d).chart where
  cover := (torusAtlasR b hb d).cover
  holomorphic := (torusAtlasR b hb d).holo
  weight i _ := Complex.normSq (scaleR b d i)
  smooth _ := contDiffOn_const
  positive i _ _ := normSq_scaleR_pos b hb d i
  transform i j z hz := by
    change Complex.normSq (scaleR b d i) =
      Complex.normSq (deriv (transition (chartR b hb d) i j) z) * Complex.normSq (scaleR b d j)
    rw [transitionR_deriv b hb d i j hz, map_div₀]
    have := (normSq_scaleR_pos b hb d j).ne'
    field_simp

/-! ### The marked flat torus with reserved charts as a `GeometricSurface` -/

/-- The flat torus on `torusAtlasR` with spin character `(ε, δ)`, an arbitrary metric and period
data. -/
def torusRSurfaceWith (ε δ : Bool) (M : AtlasMetric (torusAtlasR b hb d).chart) {κ : Type}
    [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ) (α β : κ → ℝ) : GeometricSurface where
  carrier := FlatTorus
  atlas := torusAtlasR b hb d
  spin := torusSpinR b hb d ε δ
  metric := M
  ι := κ
  period := Ω
  charα := α
  charβ := β

/-- The sub-atlas of the four flat charts. -/
abbrev flatInR : Bool × Bool → IdxR d := fun k => Sum.inl (Sum.inl k)

theorem torusR_spin_restrict_eq (ε δ : Bool) :
    restrictAtlas (spinLineAtlas (torusSpinR b hb d ε δ)) (flatInR d) (torusAtlas 0 b hb).cover =
      spinLineAtlas (torusSpin 0 b hb ε δ) := by
  refine lineAtlas_eq_of rfl HEq.rfl (heq_of_eq ?_)
  funext k l z
  change spinLineCoeff (torusSpinR b hb d ε δ) (flatInR d k) (flatInR d l) z =
    spinLineCoeff (torusSpin 0 b hb ε δ) k l z
  by_cases hz : z ∈ (transition (torusAtlas 0 b hb).chart k l).source
  · rw [spinLineCoeff_of_mem (torusSpinR b hb d ε δ) (flatInR d k) (flatInR d l) hz,
      spinLineCoeff_of_mem (torusSpin 0 b hb ε δ) k l hz]
    change chartRootR b d (flatInR d k) / chartRootR b d (flatInR d l) *
        charExp ε δ (lift (flatIdxR d (flatInR d k)) _ - lift (flatIdxR d (flatInR d l)) _) = _
    simp only [chartRootR, chartRootT, flatIdxR, flatIdx, div_one, one_mul]
    rfl
  · exact ((spinLineAtlas (torusSpinR b hb d ε δ)).coeff_zero (flatInR d k) (flatInR d l) z
      hz).trans ((spinLineAtlas (torusSpin 0 b hb ε δ)).coeff_zero k l z hz).symm

theorem torusRFlat_inl (k : Bool × Bool) (z : ℂ) :
    (torusRFlat b hb d).weight (flatInR d k) z = (torusFlatMetric 0 b hb).weight k z := by
  change Complex.normSq (1 : ℂ) = 1
  exact Complex.normSq_one

theorem torusR_scalar_invariants :
    paperStructureConst (surfaceScalarAtlas (torusAtlasR b hb d))
        (surfaceScalarPartition (torusAtlasR b hb d))
        (surfaceScalarArea (torusAtlasR b hb d) (torusRFlat b hb d))
        (surfaceScalarMetric (torusAtlasR b hb d)) =
      paperStructureConst (surfaceScalarAtlas (torusAtlas 0 b hb))
        (surfaceScalarPartition (torusAtlas 0 b hb))
        (surfaceScalarArea (torusAtlas 0 b hb) (torusFlatMetric 0 b hb))
        (surfaceScalarMetric (torusAtlas 0 b hb)) := by
  have σ := (restrictEnergySectionEquiv (surfaceScalarAtlas (torusAtlasR b hb d)) (flatInR d)
    (torusAtlas 0 b hb).cover
    (surfaceScalarPartition (torusAtlasR b hb d)) (surfaceScalarPartition (torusAtlas 0 b hb))
    (surfaceScalarArea (torusAtlasR b hb d) (torusRFlat b hb d))
    (surfaceScalarMetric (torusAtlasR b hb d))).trans
    (partitionEnergySectionEquiv (𝔛 := surfaceScalarAtlas (torusAtlas 0 b hb))
      (surfaceScalarPartition (torusAtlas 0 b hb)) (surfaceScalarPartition (torusAtlas 0 b hb))
      (A' := surfaceScalarArea (torusAtlas 0 b hb) (torusFlatMetric 0 b hb))
      (H' := surfaceScalarMetric (torusAtlas 0 b hb))
      (fun k z _ => torusRFlat_inl b hb d k z) (fun _ _ _ => rfl))
  exact (spectralInvariants_of_sectionEquiv σ).2.2.2.2.2

theorem torusR_spin_invariants (ε δ : Bool) :
    paperLogDet (spinLineAtlas (torusSpinR b hb d ε δ))
        (spinAnalyticPartition (torusSpinR b hb d ε δ))
        (spinAnalyticArea (torusSpinR b hb d ε δ) (torusRFlat b hb d))
        (spinAnalyticMetric (torusSpinR b hb d ε δ) (torusRFlat b hb d)) =
      paperLogDet (spinLineAtlas (torusSpin 0 b hb ε δ))
        (spinAnalyticPartition (torusSpin 0 b hb ε δ))
        (spinAnalyticArea (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb))
        (spinAnalyticMetric (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb)) := by
  have σ := (restrictEnergySectionEquiv (spinLineAtlas (torusSpinR b hb d ε δ)) (flatInR d)
    (torusAtlas 0 b hb).cover
    (spinAnalyticPartition (torusSpinR b hb d ε δ))
    (anyPartition (restrictAtlas (spinLineAtlas (torusSpinR b hb d ε δ)) (flatInR d)
      (torusAtlas 0 b hb).cover))
    (spinAnalyticArea (torusSpinR b hb d ε δ) (torusRFlat b hb d))
    (spinAnalyticMetric (torusSpinR b hb d ε δ) (torusRFlat b hb d))).trans
    (energyEquivOfEq (torusR_spin_restrict_eq b hb d ε δ) _ _ _
      (spinAnalyticPartition (torusSpin 0 b hb ε δ))
      (spinAnalyticArea (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb))
      (spinAnalyticMetric (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb))
      (fun k z _ => by
        rw [cast_eq]
        exact torusRFlat_inl b hb d k z)
      (fun k z _ => by
        rw [cast_eq]
        change 1 / Real.sqrt ((torusRFlat b hb d).weight (flatInR d k) z) =
          1 / Real.sqrt ((torusFlatMetric 0 b hb).weight k z)
        rw [torusRFlat_inl]))
  exact (spectralInvariants_of_sectionEquiv σ).2.2.2.2.1

/-- **Atlas independence on `torusAtlasR`**: J with the flat metric is J on the four-chart flat
torus. -/
theorem torusR_atlas_J (ε δ : Bool) {κ : Type} [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ)
    (α β : κ → ℝ) :
    surfacePaperJ (torusAtlasR b hb d) (torusSpinR b hb d ε δ) (torusRFlat b hb d) Ω α β =
      surfacePaperJ (torusAtlas 0 b hb) (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb) Ω α β := by
  rw [surfacePaperJ_eq, surfacePaperJ_eq]
  unfold surfaceSpinPaperLogDet surfaceStructureConst
  rw [torusR_spin_invariants, torusR_scalar_invariants]

/-- Metric + atlas independence on `torusAtlasR`, given `h⁰(S) = 0`. -/
theorem torusR_J_eq_flat (ε δ : Bool) (M : AtlasMetric (torusAtlasR b hb d).chart)
    (h0 : (spinCocycle (torusSpinR b hb d ε δ)).h0 = 0) {κ : Type} [Fintype κ]
    [DecidableEq κ] (Ω : Matrix κ κ ℂ) (α β : κ → ℝ) :
    surfacePaperJ (torusAtlasR b hb d) (torusSpinR b hb d ε δ) M Ω α β =
      surfacePaperJ (torusAtlas 0 b hb) (torusSpin 0 b hb ε δ) (torusFlatMetric 0 b hb) Ω α β := by
  have hW : ∀ i z, z ∈ ((torusAtlasR b hb d).chart i).target → M.weight i z =
      (conformalAtlasMetric (torusAtlasR b hb d) (torusRFlat b hb d)
        (logRatioWeight (torusAtlasR b hb d) M (torusRFlat b hb d))).weight i z :=
    fun i _ hz =>
      (conformal_logRatio_weight (torusAtlasR b hb d) M (torusRFlat b hb d) i hz).symm
  have h0' := (zeroModeCard_eq_h0 (spinLineAtlas (torusSpinR b hb d ε δ))
    (spinAnalyticPartition (torusSpinR b hb d ε δ))
    (spinAnalyticArea (torusSpinR b hb d ε δ) (torusRFlat b hb d))
    (spinAnalyticMetric (torusSpinR b hb d ε δ) (torusRFlat b hb d))).trans h0
  rw [surfacePaperJ_congr (torusAtlasR b hb d) (torusSpinR b hb d ε δ) hW,
    surfacePaperJ_metric_independent'' (torusAtlasR b hb d) (torusSpinR b hb d ε δ)
      (torusRFlat b hb d) _ inferInstance h0' Ω α β]
  exact torusR_atlas_J b hb d ε δ Ω α β

/-! ### The model and its vanishing -/

/-- **Flat torus model on the extended atlas.** `X` is `torusRSurfaceWith b hb d ε δ M Ω α β` for
an even spin kind `c` with character `(ε, δ)`, an arbitrary metric `M`, and period /
characteristic data with the θ-norm of `((i b), genusOneSpinCharacteristic c)`. -/
def TorusRModel (X : GeometricSurface) : Prop :=
  ∃ (b : ℝ) (hb : 0 < b) (d : ℕ) (c : ArithCoh.Jorgenson.ForwardFlatTorus.SpinDoubleCoverKind)
    (ε δ : Bool) (M : AtlasMetric (torusAtlasR b hb d).chart) (κ : Type) (_ : Fintype κ)
    (_ : DecidableEq κ) (Ω : Matrix κ κ ℂ) (α β : κ → ℝ),
    ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverEpsilon c = ε ∧
      ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverDelta c = δ ∧
      X = torusRSurfaceWith b hb d ε δ M Ω α β ∧
      thetaCharNormSq Ω α β = thetaCharNormSq (fun _ _ : Unit => originalEllipticTau 0 b)
        (fun _ => (genusOneSpinCharacteristic c).1) (fun _ => (genusOneSpinCharacteristic c).2)

omit hb d in
/-- **J = 0 on `TorusRModel`s**, given `h⁰(S) = 0` (which `Admissible` provides). -/
theorem TorusRModel.J_eq_zero {X : GeometricSurface} (hX : TorusRModel X)
    (h0 : (spinCocycle X.spin).h0 = 0) : X.J = 0 := by
  obtain ⟨b, hb, d, c, ε, δ, M, κ, _, _, Ω, α, β, hε, hδ, rfl, hθ⟩ := hX
  subst hε hδ
  have h0' : (spinCocycle (torusSpinR b hb d
      (ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverEpsilon c)
      (ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverDelta c))).h0 = 0 := h0
  exact (torusR_J_eq_flat b hb d _ _ M h0' Ω α β).trans
    ((surfacePaperJ_theta_congr (torusAtlas 0 b hb) _ (torusFlatMetric 0 b hb) hθ).trans
      (flatTorus_J_unit b hb c))

end ArithCoh.Jorgenson.Degeneration.TowerLowGenus
