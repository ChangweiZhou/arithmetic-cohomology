import FaltingsRRActualOriginalOmegaPointMetric
import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen
import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian
import RequestProject.Archimedean.ComplexFibreGlobalAreaMeasure

/-! # d2. The ω metric interface, with its instance (arch lane, M0(c))

Interface `ArakelovOmegaMetric` of FRR_ROADMAP_NOETHER.md §(d) d2, compiled together
with its instance `ArakelovOmegaMetric.residue`, built from the ported Codex residue core
`actualOriginalOmegaPointCore` (rr/FaltingsRRActualOriginalOmegaPointMetric.lean).
The concrete metric is unfolded only in this file.

The residue limit of the instance (`arakelovOmegaResidue_tendsto`, about 30 lines) is
derived from the HEAD Green ratio limit `complexFibreMultiplicativeGreen_ratio_limit`.
That is the same lemma that `actualGreenResidue_chart_change` / `_rescaling`
(rr/FaltingsRRActualGreenCoordinateCovariance.lean) use; those lemmas give the chart and
rescaling covariance and are not needed here.

`ArakelovOmegaMetric.norm_unique` proves that the fields determine `norm`, so no consumer
theorem taking an `ArakelovOmegaMetric` has a free metric in its conclusion (§(f).3).

## Deviation from roadmap

1. Indexed by an embedding `σ : K →+* ℂ` instead of a place `w`; use `w.embedding`.
   The parameters are `(C σ hSmooth P A hConnected)`: the Green function `G_A` needs `P`
   and `hConnected` as well. `C` is an `LCIProjectiveFlatRelativeCurve`, as `omegaAdj`
   requires.
2. `residue` is stated for ONE coordinate per point, the canonical chart coordinate
   `z_p := arakelovOmegaChart p` (the HEAD global chart at p, restricted to the canonical
   unit frame). It is not stated for every local coordinate `z`. Its differential
   `dz_p := arakelovOmegaDz p` is the point value at p of the actual Kähler frame
   `cotangentFrame p` (= d of the same chart coordinate function), carried to ω by the
   global `omegaAdjKaehlerIso`. One coordinate per point already determines a homogeneous
   norm (`norm_unique`). For other coordinates, covariance holds at the level of limits
   (`actualGreenResidue_chart_change`). Stating it for the differential of an ARBITRARY
   chart would first need that differential as an element of the ω fibre; that is not in
   M0 and not done.
3. "homogeneous" is the field `norm_smul`. "positive" is NOT a field: it is the theorem
   `ArakelovOmegaMetric.norm_pos`, which follows from the fields.
4. `OmegaAdmissible` is `ArakelovOmegaMetric.OmegaAdmissible`, a Prop only (NOT proved).
   It states c₁(ω̂) = (2g−2)·μ_A in weak form on every cotangent frame domain U_c, with
   test functions supported in U_c. Here c₁ = (∂∂̄/πi) log‖dz_c‖, and
   (∂∂̄/πi)φ = (Δ_F φ)·μ_A with Δ_F the HEAD `complexFibreSmoothScalarFaltingsLaplacian`
   (the same convention as the weak Green identity
   `complexFibreGlobalCutoffNegLog_faltings_weak_identity`). The genus g is
   `dim_K H¹(X_K, O)`. It is stated for the given density `A`; M4 is
   `OmegaAdmissible` at A = μ_Ar.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology Classical
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance arakelovOmegaPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "F" => complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ

/-! ### The canonical coordinate and its differential -/

/-- The canonical chart coordinate `z_p` at `p`: the HEAD global chart at `p`,
restricted to the canonical unit frame. Its value at `p` is the Green pole
`complexFibreCutoffLogChartPole p`. -/
abbrev arakelovOmegaChart (p : Pt) : OpenPartialHomeomorph Pt ℂ :=
  complexFibreLineFrameChart C₀ σ hSmooth O (complexFibreCanonicalUnitFrameChart C₀ σ p)

theorem arakelovOmegaFrame_range (c p : Pt)
    (hp : p.val default ∈ cotangentFrameDom C₀ σ hSmooth c) :
    Set.range p.val ⊆ (cotangentFrameDom C₀ σ hSmooth c : Set (complexFibre C₀ σ)) := by
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x default]
  exact hp

/-- `dz_c` at a point `p` of the frame domain of `c`: the point value of the actual
Kähler frame `cotangentFrame c` (= d of the chart coordinate at `c`), carried to
ω = omegaAdj by the global `omegaAdjKaehlerIso`. -/
def arakelovOmegaFrameDifferential (c p : Pt)
    (hp : p.val default ∈ cotangentFrameDom C₀ σ hSmooth c) :
    GeometricComplexPointFibre F p.val :=
  (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback p.val).mapIso (omegaAdjKaehlerIso C σ hSmooth))).toLinearEquiv).symm
    (geometricComplexPointSection (complexFibreMap C₀ σ).kaehler p.val
      (cotangentFrameDom C₀ σ hSmooth c) (arakelovOmegaFrame_range C σ hSmooth c p hp)
      (((cotangentFrame C₀ σ hSmooth c).e (cotangentFrameDom C₀ σ hSmooth c) le_rfl).symm 1))

/-- `dz_p` at `p` itself, for the canonical coordinate at `p`. -/
abbrev arakelovOmegaDz (p : Pt) : GeometricComplexPointFibre F p.val :=
  arakelovOmegaFrameDifferential C σ hSmooth p p (cotangentFrameDom_mem C₀ σ hSmooth p)

/-! ### The interface -/

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

/-- **d2.** A metric on the point fibres of ω = omegaAdj over X_σ which is the
residue metric of the Green function G_A:
* `norm_smul`: homogeneous;
* `residue`: ‖dz_p‖(p) = lim_{q→p, q≠p} |z_p(q) − z_p(p)| / G_A(p, q), for the
  canonical coordinate z_p at every point p.
These determine `norm` (`norm_unique`); positivity is `norm_pos`. Admissibility
(c₁ = (2g−2)μ, M4) is the separate Prop `OmegaAdmissible`. -/
structure ArakelovOmegaMetric where
  norm : ∀ p : Pt, GeometricComplexPointFibre F p.val → ℝ
  norm_smul : ∀ (p : Pt) (c : ℂ) (v : GeometricComplexPointFibre F p.val),
    norm p (c • v) = ‖c‖ * norm p v
  residue : ∀ p : Pt,
    Tendsto (fun q : Pt => ‖arakelovOmegaChart C σ hSmooth p q -
        arakelovOmegaChart C σ hSmooth p p‖ /
          complexFibreMultiplicativeGreen C₀ σ hSmooth P A hConnected p q)
      (𝓝[≠] p) (𝓝 (norm p (arakelovOmegaDz C σ hSmooth p)))

/-- The genus g = dim_K H¹(X_K, O). -/
def ArakelovOmegaMetric.genus : ℕ :=
  Module.finrank K (HR (baseHom (genericFibreMap C₀))
    (SheafOfModules.unit (genericFibre C₀).ringCatSheaf) 1)

/-- **M4 target (NOT proved).** Admissibility c₁(ω̂) = (2g−2)·μ_A, in weak form on
the frame domain U_c of every point c: for every smooth φ supported in U_c,
∫ log‖dz_c‖ · Δ_F φ dμ_A = (2g−2) ∫ φ dμ_A, where (∂∂̄/πi)φ = (Δ_F φ)μ_A. -/
def ArakelovOmegaMetric.OmegaAdmissible
    (M : ArakelovOmegaMetric C σ hSmooth P A hConnected) : Prop :=
  ∀ (c : Pt) (φ : complexFibreSmoothScalarSubmodule C₀ σ hSmooth),
    tsupport φ.val ⊆ {q : Pt | q.val default ∈ cotangentFrameDom C₀ σ hSmooth c} →
      (∫ q, (((if h : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c then
            Real.log (M.norm q (arakelovOmegaFrameDifferential C σ hSmooth c q h))
          else 0 : ℝ) : ℂ) *
          (complexFibreSmoothScalarFaltingsLaplacian C₀ σ hSmooth A φ).val q)
        ∂(complexFibreGlobalAreaMeasure C₀ σ hSmooth O P A)) =
      (2 * (ArakelovOmegaMetric.genus C : ℂ) - 2) *
        ∫ q, φ.val q ∂(complexFibreGlobalAreaMeasure C₀ σ hSmooth O P A)

/-! ### The instance: the ported residue core at every point -/

/-- The cotangent coordinate at an ARBITRARY point; the body is
`OriginalOmegaPointMetric.actualCotangentPointCoordinate` with the support point
replaced by `p` (`actualCotangentPointCoordinate_eq`). -/
def arakelovOmegaCotangentCoordinate (p : Pt) :
    GeometricComplexPointFibre (complexFibreMap C₀ σ).kaehler p.val ≃ₗ[ℂ] ℂ :=
  let q := complexRationalPointLift C₀ σ (cotangentFrameDom C₀ σ hSmooth p) p
    (cotangentFrameDom_mem C₀ σ hSmooth p)
  let hq : q.val ≫ (cotangentFrameDom C₀ σ hSmooth p).ι = p.val := congrArg Subtype.val
    (complexRationalPointLift_inclusion C₀ σ (cotangentFrameDom C₀ σ hSmooth p) p
      (cotangentFrameDom_mem C₀ σ hSmooth p))
  ArithCoh.Faltings.RootCoordinateRefinement.actualPointCoordinates
    (complexFibreMap C₀ σ).kaehler p.val (cotangentFrameDom C₀ σ hSmooth p) q.val hq
    (cotangentFrame C₀ σ hSmooth p)

/-- The ω point coordinate at an arbitrary point (global omegaAdj map, then the
cotangent coordinate). -/
def arakelovOmegaPointCoordinate (p : Pt) : GeometricComplexPointFibre F p.val ≃ₗ[ℂ] ℂ :=
  (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback p.val).mapIso (omegaAdjKaehlerIso C σ hSmooth))).toLinearEquiv).trans
      (arakelovOmegaCotangentCoordinate C σ hSmooth p)

/-- The ported residue core at an arbitrary point. -/
def arakelovOmegaResidueCore (p : Pt) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre F p.val) :=
  geometricFibreWeightedHermitianCore F p.val (arakelovOmegaPointCoordinate C σ hSmooth p)
    (Real.exp (-((complexFibreLogRegularPart C₀ σ hSmooth P A hConnected p).val p).re))
    (Real.exp_pos _)

/-- The norm of the residue core. -/
def arakelovOmegaResidueNorm (p : Pt) (v : GeometricComplexPointFibre F p.val) : ℝ :=
  letI := arakelovOmegaResidueCore C σ hSmooth P A hConnected p
  letI : NormedAddCommGroup (GeometricComplexPointFibre F p.val) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  ‖v‖

section Bridge
variable (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (i : actualHorizontalResidueSupportIndex C E σ)

/-- Equality with the existing support-point construction. -/
theorem ArakelovOmegaMetric.actualCotangentPointCoordinate_eq :
    OriginalOmegaPointMetric.actualCotangentPointCoordinate C E σ hSmooth i =
      arakelovOmegaCotangentCoordinate C σ hSmooth
        (actualHorizontalResidueSupportPoint C E σ i) := rfl

theorem ArakelovOmegaMetric.actualOmegaPointCoordinate_eq :
    OriginalOmegaPointMetric.actualOmegaPointCoordinate C E σ hSmooth i =
      arakelovOmegaPointCoordinate C σ hSmooth
        (actualHorizontalResidueSupportPoint C E σ i) := rfl

/-- At the actual horizontal support points, the core of the instance IS
`actualOriginalOmegaPointCore`. -/
theorem ArakelovOmegaMetric.actualOriginalOmegaPointCore_eq :
    OriginalOmegaPointMetric.actualOriginalOmegaPointCore C E σ hSmooth i P A hConnected =
      arakelovOmegaResidueCore C σ hSmooth P A hConnected
        (actualHorizontalResidueSupportPoint C E σ i) := rfl
end Bridge

theorem arakelovOmegaResidueNorm_apply (p : Pt) (v : GeometricComplexPointFibre F p.val) :
    arakelovOmegaResidueNorm C σ hSmooth P A hConnected p v =
      ‖arakelovOmegaPointCoordinate C σ hSmooth p v‖ *
        Real.exp (((complexFibreLogRegularPart C₀ σ hSmooth P A hConnected p).val p).re) := by
  unfold arakelovOmegaResidueNorm
  rw [arakelovOmegaResidueCore, geometricFibreWeightedHermitianCore_norm,
    Real.exp_neg, div_inv_eq_mul]

theorem arakelovOmegaPointCoordinate_dz (p : Pt) :
    arakelovOmegaPointCoordinate C σ hSmooth p (arakelovOmegaDz C σ hSmooth p) = 1 := by
  unfold arakelovOmegaPointCoordinate arakelovOmegaDz arakelovOmegaFrameDifferential
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact ArithCoh.Faltings.RootCoordinateRefinement.actualPointCoordinates_generator _ _ _ _ _
    (arakelovOmegaFrame_range C σ hSmooth p p (cotangentFrameDom_mem C₀ σ hSmooth p)) _

/-- **The residue limit** of the instance: for the canonical coordinate z_p,
|z_p(q) − z_p(p)| / G_A(p, q) → exp(Re R_p(p)) as q → p, q ≠ p. -/
theorem arakelovOmegaResidue_tendsto (p : Pt) :
    Tendsto (fun q : Pt => ‖arakelovOmegaChart C σ hSmooth p q -
        arakelovOmegaChart C σ hSmooth p p‖ /
          complexFibreMultiplicativeGreen C₀ σ hSmooth P A hConnected p q)
      (𝓝[≠] p)
      (𝓝 (Real.exp (((complexFibreLogRegularPart C₀ σ hSmooth P A hConnected p).val p).re))) := by
  let φ := arakelovOmegaChart C σ hSmooth p
  have hp : p ∈ φ.source :=
    complexFibreLineFrameChart_mem_source C₀ σ hSmooth O (complexFibreCanonicalUnitFrameChart C₀ σ p)
  have hs : ∀ᶠ q in 𝓝[≠] p, q ∈ φ.source :=
    nhdsWithin_le_nhds (φ.open_source.mem_nhds hp)
  have hφ : Tendsto φ (𝓝[≠] p) (𝓝[≠] (φ p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((φ.continuousAt hp).tendsto).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hs, self_mem_nhdsWithin] with q hq hqp
    intro heq
    exact hqp (φ.injOn hq hp heq)
  have h1 := complexFibreMultiplicativeGreen_ratio_limit C₀ σ hSmooth P A hConnected p
  have h3 : Tendsto (fun q : Pt => complexFibreMultiplicativeGreen C₀ σ hSmooth P A hConnected p q /
      ‖φ q - φ p‖) (𝓝[≠] p)
      (𝓝 (Real.exp (-((complexFibreLogRegularPart C₀ σ hSmooth P A hConnected p).val p).re))) := by
    refine (h1.comp hφ).congr' ?_
    filter_upwards [hs] with q hq
    change complexFibreMultiplicativeGreen C₀ σ hSmooth P A hConnected p (φ.symm (φ q)) /
      ‖φ q - φ p‖ = _
    rw [φ.left_inv hq]
  have h4 := h3.inv₀ (Real.exp_pos _).ne'
  simp only [inv_div] at h4
  rwa [← Real.exp_neg, neg_neg] at h4

/-- **Instance of d2**: the ported residue core `actualOriginalOmegaPointCore`, at every
point (`actualOriginalOmegaPointCore_eq`). -/
def ArakelovOmegaMetric.residueMetric : ArakelovOmegaMetric C σ hSmooth P A hConnected where
  norm := arakelovOmegaResidueNorm C σ hSmooth P A hConnected
  norm_smul p c v := by
    rw [arakelovOmegaResidueNorm_apply, arakelovOmegaResidueNorm_apply, map_smul,
      smul_eq_mul, norm_mul, mul_assoc]
  residue p := by
    rw [arakelovOmegaResidueNorm_apply, arakelovOmegaPointCoordinate_dz, norm_one, one_mul]
    exact arakelovOmegaResidue_tendsto C σ hSmooth P A hConnected p

/-! ### Consequences of the fields (no concrete metric is unfolded below) -/

include hSmooth in
/-- Points of X_σ are not isolated: the punctured neighbourhood filter is nontrivial. -/
theorem arakelovOmegaPoint_nhdsNE_neBot (p : Pt) : (𝓝[≠] p).NeBot := by
  let φ := arakelovOmegaChart C σ hSmooth p
  have hp : p ∈ φ.source :=
    complexFibreLineFrameChart_mem_source C₀ σ hSmooth O (complexFibreCanonicalUnitFrameChart C₀ σ p)
  have ht : φ p ∈ φ.target := φ.map_source hp
  have hsymm : Tendsto φ.symm (𝓝[≠] (φ p)) (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := (φ.continuousAt_symm ht).tendsto
      rw [φ.left_inv hp] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (φ.open_target.mem_nhds ht), self_mem_nhdsWithin]
        with z hz hzp
      intro heq
      apply hzp
      change z = φ p
      rw [← φ.right_inv hz]
      exact congrArg φ heq
  exact hsymm.neBot

namespace ArakelovOmegaMetric
variable {C σ hSmooth P A hConnected}

/-- The fibre is spanned by dz_p, so a homogeneous norm is determined by ‖dz_p‖. -/
theorem norm_eq_coordinate (M : ArakelovOmegaMetric C σ hSmooth P A hConnected) (p : Pt)
    (v : GeometricComplexPointFibre F p.val) :
    M.norm p v = ‖arakelovOmegaPointCoordinate C σ hSmooth p v‖ *
      M.norm p (arakelovOmegaDz C σ hSmooth p) := by
  have hv : v = (arakelovOmegaPointCoordinate C σ hSmooth p v) • arakelovOmegaDz C σ hSmooth p := by
    apply (arakelovOmegaPointCoordinate C σ hSmooth p).injective
    rw [map_smul, arakelovOmegaPointCoordinate_dz, smul_eq_mul, mul_one]
  conv_lhs => rw [hv]
  rw [M.norm_smul]

/-- The residue field pins ‖dz_p‖(p) to the actual Green limit. -/
theorem norm_dz (M : ArakelovOmegaMetric C σ hSmooth P A hConnected) (p : Pt) :
    M.norm p (arakelovOmegaDz C σ hSmooth p) =
      Real.exp (((complexFibreLogRegularPart C₀ σ hSmooth P A hConnected p).val p).re) := by
  haveI := arakelovOmegaPoint_nhdsNE_neBot C σ hSmooth p
  exact tendsto_nhds_unique (M.residue p) (arakelovOmegaResidue_tendsto C σ hSmooth P A hConnected p)

/-- **Uniqueness**: any two `ArakelovOmegaMetric`s have the same norm. -/
theorem norm_unique (M M' : ArakelovOmegaMetric C σ hSmooth P A hConnected) :
    M.norm = M'.norm := by
  funext p v
  rw [M.norm_eq_coordinate, M'.norm_eq_coordinate, M.norm_dz, M'.norm_dz]

theorem norm_eq_residueMetric (M : ArakelovOmegaMetric C σ hSmooth P A hConnected) :
    M.norm = (residueMetric C σ hSmooth P A hConnected).norm :=
  M.norm_unique _

/-- Positivity follows from the fields. -/
theorem norm_pos (M : ArakelovOmegaMetric C σ hSmooth P A hConnected) (p : Pt)
    (v : GeometricComplexPointFibre F p.val) (hv : v ≠ 0) : 0 < M.norm p v := by
  rw [M.norm_eq_coordinate, M.norm_dz]
  refine mul_pos (norm_pos_iff.mpr ?_) (Real.exp_pos _)
  exact (arakelovOmegaPointCoordinate C σ hSmooth p).map_ne_zero_iff.mpr hv

end ArakelovOmegaMetric
end ArithCoh.Faltings.RiemannRochConstruction
