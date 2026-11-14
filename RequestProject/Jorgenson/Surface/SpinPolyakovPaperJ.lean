module

public import RequestProject.Jorgenson.Surface.SpinPolyakov
public import RequestProject.Jorgenson.Surface.SurfacePaperJ
public import RequestProject.Jorgenson.Surface.AtlasScalarPolyakov

/-!
# Metric independence of Jorgenson's J on a fixed surface

On `(M, S, Q)` (finite holomorphic atlas, spin structure `Q`), for a conformal metric `A` and a
smooth weight `Φ` (`W : ComplexFibreSmoothWeight (surfaceScalarAtlas S)`), let
`A₁ = conformalAtlasMetric A W = e^Φ A` (an `AtlasMetric`). Then, with the paper's operators
`4Δ` (`surfacePaperJ`, `SurfacePaperJ.lean`) and `Y = ∫ΦK₀dµ₀ − ¼∑∫ΦρΔ_euclΦ`
(`= ∫Φ·½(K₀dµ₀ + K₁dµ₁)`, `spinLocal_eq_average`):

* `surfaceSpinPaperLogDet_conformal` (spin Polyakov, j = ½):
  `log det(4Δ_S)(A₁) − log det(4Δ_S)(A) = Z₁ + Z₂ + Y/(24π)`;
* `surfaceStructureConst_conformal` (scalar Polyakov, j = 0, connected `M`):
  `c_{Δ,A₁} − c_{Δ,A} = −Y/(12π)`;
* `surfacePaperJ_conformal`: hence `J(A₁) − J(A) = 4(Z₁ + Z₂)`: the **local terms cancel** in
  `4[log det Δ_S + ½ c_Δ]` (`4(Y/24π − ½·Y/12π) = 0`);
* `surfacePaperJ_metric_independent`: if moreover `h⁰(S) = 0` (no zero modes of `Δ_S` at `A`
  and at `A₁`), then `J(A₁) = J(A)`.

Comparison with the paper (Jorgenson 2019, Prop. 1.1): with `c₁(µ) = −K dµ/2π`,
`X = ∫ φ·½(c₁(µ₁) + c₁(µ₀)) = −Y/2π`, the two formulas read
`Δ c_Δ = (1/6) X` (the paper's `j = 0` display, verbatim) and `Δ log det Δ_S = −(1/12) X`,
i.e. `Δ(log det* − L²-part) = (j² − j + 1/6) X` at `j = 0, ½`. (Prop. 1.1 as printed states this
for `log H_Q` with `H_Q = H_{L²}·(det*)⁻¹`, which has the opposite overall sign; the ratio `−½`
of the two coefficients, and hence the cancellation in J, is the same in either convention.)

Inputs: connectedness of `M` (scalar zero modes = constants) and the Hodge-star step
`SpinHodgeStep` on the spin line (named hypothesis; see `SpinPolyakov.lean`).
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Theta
open ArithCoh.Archimedean.AtlasPort.SpinPolyakov

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  (S : FiniteHolAtlas M) (Q : SpinAtlas S) (A : AtlasMetric S.chart)
  (W : ComplexFibreSmoothWeight (surfaceScalarAtlas S))

/-- The weight `Φ` read on the spin line (same function, same charts). -/
def spinWeight : ComplexFibreSmoothWeight (spinLineAtlas Q) where
  fn := W.fn
  smooth := W.smooth
  bound := W.bound
  bound_nonneg := W.bound_nonneg
  abs_le := W.abs_le

/-- The conformal metric `e^Φ A`. -/
def conformalAtlasMetric : AtlasMetric S.chart where
  cover := A.cover
  holomorphic := A.holomorphic
  weight := (W.conformalArea (surfaceScalarArea S A) 1).weight
  smooth := (W.conformalArea (surfaceScalarArea S A) 1).smooth
  positive := (W.conformalArea (surfaceScalarArea S A) 1).positive
  transform := (W.conformalArea (surfaceScalarArea S A) 1).transition

theorem conformalAtlasMetric_weight (i : S.ι) (z : ℂ) :
    (conformalAtlasMetric S A W).weight i z = Real.exp (1 * W.chart i z) * A.weight i z := rfl

theorem surfaceScalarArea_conformal :
    surfaceScalarArea S (conformalAtlasMetric S A W) = W.conformalArea (surfaceScalarArea S A) 1 :=
  areaDensity_ext rfl

theorem spinAnalyticArea_conformal :
    spinAnalyticArea Q (conformalAtlasMetric S A W) =
      (spinWeight S Q W).conformalArea (spinAnalyticArea Q A) 1 :=
  areaDensity_ext rfl

theorem isSpinMetric_spinAnalytic (A : AtlasMetric S.chart) :
    IsSpinMetric (spinAnalyticArea Q A) (spinAnalyticMetric Q A) := fun _ _ => rfl

/-- The curvature data of the spin side are those of the scalar side (same charts, partition,
area density and weight). -/
theorem spinLocal_spin_eq_scalar :
    spinLocal (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinWeight S Q W) =
      spinLocal (surfaceScalarPartition S) (surfaceScalarArea S A) W := rfl

/-- The Hodge-star step for the spin data of `A` and the weight `Φ`. -/
abbrev SurfaceSpinHodgeStep : Prop :=
  SpinHodgeStep (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A)
    (spinWeight S Q W)

/-- `Z₁ + Z₂`: the zero-mode traces of the spin Laplacian along the two conformal families. -/
def surfaceSpinZeroModeTerm : ℝ :=
  (∫ u in (0 : ℝ)..1, (scaleWeight (spinWeight S Q W) (1 / 2)).zeroModeTrace
      (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A) u) +
    (∫ u in (0 : ℝ)..1, (scaleWeight (spinWeight S Q W) (1 / 2)).zeroModeTrace
      (spinAnalyticPartition Q)
      ((scaleWeight (spinWeight S Q W) (1 / 2)).conformalArea (spinAnalyticArea Q A) 1)
      (lineScale (scaleWeight (spinWeight S Q W) (1 / 2)) (spinAnalyticMetric Q A) (-1)) u)

/-- **Spin Polyakov (j = ½) on the surface**, paper normalization `log det(4Δ_S)`. -/
theorem surfaceSpinPaperLogDet_conformal (hstep : SurfaceSpinHodgeStep S Q A W) :
    surfaceSpinPaperLogDet S Q (conformalAtlasMetric S A W) - surfaceSpinPaperLogDet S Q A =
      surfaceSpinZeroModeTerm S Q A W +
        spinLocal (surfaceScalarPartition S) (surfaceScalarArea S A) W / (24 * Real.pi) := by
  unfold surfaceSpinPaperLogDet surfaceSpinZeroModeTerm
  rw [spinAnalyticArea_conformal, ← spinLocal_spin_eq_scalar S Q A W]
  exact spin_polyakov_paper (spinAnalyticPartition Q) (spinAnalyticArea Q A)
    (spinAnalyticMetric Q A) _ (spinWeight S Q W) (isSpinMetric_spinAnalytic S Q A)
    (by rw [← spinAnalyticArea_conformal]; exact isSpinMetric_spinAnalytic S Q _) hstep

/-- **Scalar Polyakov (j = 0)**: `c_{Δ,e^Φ A} − c_{Δ,A} = −Y/(12π)` (paper normalization; the
`ζ_O(0) log 4` shift is conformally invariant). -/
theorem surfaceStructureConst_conformal (hconn : ConnectedSpace M) :
    surfaceStructureConst S (conformalAtlasMetric S A W) - surfaceStructureConst S A =
      -(spinLocal (surfaceScalarPartition S) (surfaceScalarArea S A) W / (12 * Real.pi)) := by
  have hpol := polyakov_scalar_atlas (scalarLineAtlas_isScalar S.chart S.cover S.holo)
    (surfaceScalarPartition S) (surfaceScalarArea S A) (surfaceScalarMetric S) hconn
    (fun _ _ => rfl) W
  have hz := zetaZero_conformal (surfaceScalarPartition S) (surfaceScalarArea S A)
    (surfaceScalarMetric S) W
  unfold surfaceStructureConst paperStructureConst
  rw [surfaceScalarArea_conformal, paperLogDet_eq, paperLogDet_eq, hz]
  unfold Lemma62Surface.logDet Lemma62Surface.vol spinLocal
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  linear_combination hpol

/-- **The local terms cancel in J**: `J(e^Φ A) − J(A) = 4 (Z₁ + Z₂)`. -/
theorem surfacePaperJ_conformal (hconn : ConnectedSpace M) (hstep : SurfaceSpinHodgeStep S Q A W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) :
    surfacePaperJ S Q (conformalAtlasMetric S A W) Ω α β - surfacePaperJ S Q A Ω α β =
      4 * surfaceSpinZeroModeTerm S Q A W := by
  have hS := surfaceSpinPaperLogDet_conformal S Q A W hstep
  have hO := surfaceStructureConst_conformal S A W hconn
  rw [surfacePaperJ_eq, surfacePaperJ_eq]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have : spinLocal (surfaceScalarPartition S) (surfaceScalarArea S A) W / (24 * Real.pi) =
      spinLocal (surfaceScalarPartition S) (surfaceScalarArea S A) W / (12 * Real.pi) / 2 := by
    field_simp; ring
  linear_combination 4 * hS + 2 * hO + 4 * this

/-- With `h⁰(S) = 0` the zero-mode term vanishes. -/
theorem surfaceSpinZeroModeTerm_eq_zero
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A))) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q (conformalAtlasMetric S A W))
        (spinAnalyticMetric Q (conformalAtlasMetric S A W)))) = 0) :
    surfaceSpinZeroModeTerm S Q A W = 0 := by
  have hH₁ : IsSpinMetric ((spinWeight S Q W).conformalArea (spinAnalyticArea Q A) 1)
      (spinAnalyticMetric Q (conformalAtlasMetric S A W)) := by
    rw [← spinAnalyticArea_conformal]; exact isSpinMetric_spinAnalytic S Q _
  have hend := lineScale_half_eq_of_spin (spinAnalyticArea Q A) (spinAnalyticMetric Q A)
    (spinAnalyticMetric Q (conformalAtlasMetric S A W)) (spinWeight S Q W)
    (isSpinMetric_spinAnalytic S Q A) hH₁
  unfold surfaceSpinZeroModeTerm
  rw [integral_zeroModeTrace_eq_zero _ _ _ _ h0, integral_zeroModeTrace_eq_zero, add_zero]
  have hc := zeroModeCard_conformal (spinAnalyticPartition Q)
    ((scaleWeight (spinWeight S Q W) (1 / 2)).conformalArea (spinAnalyticArea Q A) 1)
    (lineScale (scaleWeight (spinWeight S Q W) (1 / 2)) (spinAnalyticMetric Q A) (-1))
    (scaleWeight (spinWeight S Q W) (1 / 2))
  rw [conformalArea_scaleWeight_twice, hend, ← spinAnalyticArea_conformal] at hc
  rw [hend, ← hc]
  exact h0₁

/-- **Metric independence of J** (`h⁰(S) = 0`, connected surface, Hodge-star step):
`J(e^Φ A) = J(A)`. -/
theorem surfacePaperJ_metric_independent (hconn : ConnectedSpace M)
    (hstep : SurfaceSpinHodgeStep S Q A W)
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A))) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q (conformalAtlasMetric S A W))
        (spinAnalyticMetric Q (conformalAtlasMetric S A W)))) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) :
    surfacePaperJ S Q (conformalAtlasMetric S A W) Ω α β = surfacePaperJ S Q A Ω α β := by
  have h := surfacePaperJ_conformal S Q A W hconn hstep Ω α β
  rw [surfaceSpinZeroModeTerm_eq_zero S Q A W h0 h0₁, mul_zero] at h
  linarith

/-- The same, with the general Hodge-star identity on the spin line in place of the single
step. -/
theorem surfacePaperJ_metric_independent_of_hodgeStar (hconn : ConnectedSpace M)
    (hS : SpinHodgeStar (spinLineAtlas Q) (spinAnalyticPartition Q))
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A))) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q (conformalAtlasMetric S A W))
        (spinAnalyticMetric Q (conformalAtlasMetric S A W)))) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) :
    surfacePaperJ S Q (conformalAtlasMetric S A W) Ω α β = surfacePaperJ S Q A Ω α β :=
  surfacePaperJ_metric_independent S Q A W hconn
    (hS.step _ _ _ (isSpinMetric_spinAnalytic S Q A)) h0 h0₁ Ω α β

end ArithCoh.Archimedean.AtlasPort.PaperJ
