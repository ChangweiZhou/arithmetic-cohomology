module

public import RequestProject.Jorgenson.Surface.HodgeStarIBP
public import RequestProject.Jorgenson.Surface.HodgeStarKernelRegularity
public import RequestProject.Jorgenson.Surface.SpinPolyakovPaperJ

/-!
# The Hodge-star step: proof of `SpinHodgeStar` and `SpinHodgeStep` on spin line atlases

On a spin line atlas (`IsSpinLine`: `g_ij² = (φ_j ∘ φ_i⁻¹)'`, i.e. `S ⊗ S ≅ K`), for an area
density `A` and metrics `H₁, H₂` with `H₂ A H₁ = 1` on the chart targets, the conjugate-linear
Hodge star `α ↦ H₁ ᾱ` (`hodgeStar`) maps the `r`-eigenspace of `∂̄∂̄*` on `(0,1)`-forms at
`(A, H₁)` bijectively onto the `r`-eigenspace of `∂̄*∂̄` on sections at `(A, H₂)`, for every real
`r` (`finrank_weakOne_eq_weak`). The abstract input (`HodgeStar.Data`) is supplied by:

* the antiunitarity of `hodgeStar` (`hodgeStar_inner`);
* integration by parts on the actual domains (`domain_ibp`);
* closed range of both Dolbeault operators (`complexFibreIntegratedDbarOperator_isClosed_range`);
* smoothness of weakly harmonic forms (`adjoint_kernel_smooth`), whose Hodge stars are smooth
  sections, hence in the operator domains.

Consequences: `spinHodgeStar_of_isSpinLine` (the general identity `SpinHodgeStar 𝔛 P`),
`spinHodgeStep_of_isSpinLine` (`SpinHodgeStep` for the spin metric), and on a surface with spin
structure `Q`, `spinLineAtlas_isSpinLine`, `surfaceSpinHodgeStep` (the hypothesis of
`surfaceSpinPaperLogDet_conformal` and `surfacePaperJ_metric_independent`) and the
unconditional `surfacePaperJ_metric_independent'`.
-/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.HodgeStar

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.SpinPolyakov

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H₁ H₂ : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The Hodge star of a weakly harmonic form lies in the opposite operator domain. -/
theorem hodgeStar_kernel_mem_domain (hdual : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      H₂.weight i z * (A.weight i z * H₁.weight i z) = 1) (hS : IsSpinLine 𝔛)
    (y : ComplexFibreFormL2 𝔛 P H₁)
    (hy : (y, 0) ∈ (complexFibreIntegratedDbarOperator 𝔛 P A H₁).adjoint.graph) :
    hodgeStar A H₁ H₂ hdual P hS y ∈ (complexFibreIntegratedDbarOperator 𝔛 P A H₂).domain := by
  obtain ⟨fm, rfl⟩ := adjoint_kernel_smooth P A H₁ hy
  rw [hodgeStar_smooth]
  exact complexFibreLineL2Embedding_mem_dbarDomain 𝔛 P A H₂ _

/-- The abstract Hodge-star data for the pair `(A, H₁)`, `(A, H₂)`. -/
theorem hodgeData (hdual : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      H₂.weight i z * (A.weight i z * H₁.weight i z) = 1) (hS : IsSpinLine 𝔛) :
    Data (complexFibreIntegratedDbarOperator 𝔛 P A H₁) (complexFibreIntegratedDbarOperator 𝔛 P A H₂)
      (hodgeStar A H₁ H₂ hdual P hS) (hodgeStar A H₂ H₁ (hdual_swap A H₁ H₂ hdual) P hS) where
  dense := complexFibreIntegratedDbarOperator_denseDomain 𝔛 P A H₁
  dense' := complexFibreIntegratedDbarOperator_denseDomain 𝔛 P A H₂
  inner_J := hodgeStar_inner A H₁ H₂ hdual P hS
  inner_J' := hodgeStar_inner A H₂ H₁ (hdual_swap A H₁ H₂ hdual) P hS
  ibp := domain_ibp P A H₁ H₂ hdual hS
  range := complexFibreIntegratedDbarOperator_isClosed_range 𝔛 P A H₁
  range' := complexFibreIntegratedDbarOperator_isClosed_range 𝔛 P A H₂
  ker := hodgeStar_kernel_mem_domain P A H₁ H₂ hdual hS
  ker' := hodgeStar_kernel_mem_domain P A H₂ H₁ (hdual_swap A H₁ H₂ hdual) hS

/-- **The Hodge-star multiplicity identity** on a spin line atlas, for every real `r`. -/
theorem finrank_weakOne_eq_weak (hS : IsSpinLine 𝔛)
    (hdual : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      H₂.weight i z * (A.weight i z * H₁.weight i z) = 1) (r : ℝ) :
    Module.finrank ℂ (complexFibreIntegratedWeakOneLaplacianEigenspace 𝔛 P A H₁ r) =
      Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace 𝔛 P A H₂ r) :=
  (hodgeData P A H₁ H₂ hdual hS).finrank_eigenspace_eq r

/-- **`SpinHodgeStar` holds on every spin line atlas.** -/
theorem spinHodgeStar_of_isSpinLine (hS : IsSpinLine 𝔛) : SpinHodgeStar 𝔛 P :=
  fun A H H' hdual r _ => finrank_weakOne_eq_weak P A H H' hS hdual r

/-- **`SpinHodgeStep` holds for the spin metric on every spin line atlas.** -/
theorem spinHodgeStep_of_isSpinLine (hS : IsSpinLine 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (W : ComplexFibreSmoothWeight 𝔛) (hH : IsSpinMetric A H) : SpinHodgeStep P A H W :=
  (spinHodgeStar_of_isSpinLine P hS).step A H W hH

end ArithCoh.Archimedean.AtlasPort.HodgeStar

namespace ArithCoh.Archimedean.AtlasPort.PaperJ

open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.HodgeStar
open ArithCoh.Archimedean.AtlasPort.SpinPolyakov
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Theta

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  (S : FiniteHolAtlas M) (Q : SpinAtlas S) (A : AtlasMetric S.chart)
  (W : ComplexFibreSmoothWeight (surfaceScalarAtlas S))

/-- The spin line of a spin structure is a spin line atlas: `g_ij² = (φ_j ∘ φ_i⁻¹)'`
(`SpinAtlas.square`). -/
theorem spinLineAtlas_isSpinLine : IsSpinLine (spinLineAtlas Q) := by
  intro i j z hz
  have hz' : z ∈ (transition S.chart i j).source := hz
  change spinLineCoeff Q i j z ^ 2 = deriv (transition S.chart i j) z
  rw [spinLineCoeff_of_mem Q i j hz']
  have hx : (S.chart i).symm z ∈ (S.chart j).source ∩ (S.chart i).source :=
    ⟨hz.2, (S.chart i).map_target hz.1⟩
  rw [Q.square j i _ hx, (S.chart i).right_inv hz.1]

/-- **The Hodge-star step on the surface**, unconditionally. -/
theorem surfaceSpinHodgeStep : SurfaceSpinHodgeStep S Q A W :=
  spinHodgeStep_of_isSpinLine (spinAnalyticPartition Q) (spinAnalyticArea Q A)
    (spinLineAtlas_isSpinLine S Q) (spinAnalyticMetric Q A) (spinWeight S Q W)
    (isSpinMetric_spinAnalytic S Q A)

/-- **The general Hodge-star identity on the spin line of a surface**, unconditionally. -/
theorem surfaceSpinHodgeStar : SpinHodgeStar (spinLineAtlas Q) (spinAnalyticPartition Q) :=
  spinHodgeStar_of_isSpinLine (spinAnalyticPartition Q) (spinLineAtlas_isSpinLine S Q)

/-- **Spin Polyakov (j = ½) on the surface**, with the Hodge-star step discharged. -/
theorem surfaceSpinPaperLogDet_conformal' :
    surfaceSpinPaperLogDet S Q (conformalAtlasMetric S A W) - surfaceSpinPaperLogDet S Q A =
      surfaceSpinZeroModeTerm S Q A W +
        spinLocal (surfaceScalarPartition S) (surfaceScalarArea S A) W / (24 * Real.pi) :=
  surfaceSpinPaperLogDet_conformal S Q A W (surfaceSpinHodgeStep S Q A W)

/-- **Metric independence of J** with the Hodge-star step discharged: for a connected surface
with `h⁰(S) = 0` at `A` and `e^Φ A`, `J(e^Φ A) = J(A)`. -/
theorem surfacePaperJ_metric_independent' (hconn : ConnectedSpace M)
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A))) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q (conformalAtlasMetric S A W))
        (spinAnalyticMetric Q (conformalAtlasMetric S A W)))) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) :
    surfacePaperJ S Q (conformalAtlasMetric S A W) Ω α β = surfacePaperJ S Q A Ω α β :=
  surfacePaperJ_metric_independent S Q A W hconn (surfaceSpinHodgeStep S Q A W) h0 h0₁ Ω α β

end ArithCoh.Archimedean.AtlasPort.PaperJ
