import RequestProject.FaltingsTalk.OmegaChange
import RequestProject.FaltingsTalk.PoissonExistence
import FaltingsArakelovAdmissibleOmegaFinal2

/-! # Faltings talk §2, M2: the curvature of `ω` with the residue metric of a general density

For ANY smooth area density `A'` (probability measure `ν = μ_{A'}/V'`), the residue metric of
`G_{A'}` on `ω` has curvature `c₁(ω, ‖·‖_{A'}) = 2g·μ_can − 2ν`, in the repo's weak framed form
(d6, `ArakelovAdmissibleOn`, which includes integrability): for every cotangent frame `dz_c`
and every smooth `t` supported in its domain,
`∫ log ‖dz_c‖_{A'} · LF_{A'} t dμ_{A'} = 2g ∫ t dμ_can − (2/V') ∫ t dμ_{A'}`.
Here `g` is the analytic genus and `μ_can = complexFibreArakelovAreaDensity` (mass 1).

Unconditional: the base case `A' = μ_can` is the repo's framed admissibility
`arakelovOmegaResidueMetric_framed_admissibleOfDegree'`, whose two analytic inputs are proved
(`arakelovGreenDiagonalRegularization_holds`, `arakelovGreenBergmanIdentity_holds`, the
A-general Bergman identity); `φ` comes from `densityPoisson_exists`. With `A' = μ_can` the
formula is `(2g − 2) μ_can`, i.e. admissibility; for `ν ≠ μ_can` the metric is not
`ν`-admissible.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology ENNReal NNReal

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ

local instance omegaCurvTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ
local instance omegaCurvMeasurable : MeasurableSpace Pt := borel Pt
local instance omegaCurvBorel : BorelSpace Pt := ⟨rfl⟩

/-- **M2.** `c₁(ω, residue metric of A') = 2g·μ_can − 2·μ_{A'}/V'` (weak framed form). -/
theorem omegaResidue_curvature
    (P : ComplexFibreFiniteFramePartition C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth)
    (hConnected : PreconnectedSpace Pt)
    (A' : ComplexFibreSmoothAreaDensity C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (c : Pt) (t : complexFibreSmoothScalarSubmodule C0 σ hSmooth)
    (ht : tsupport t.val ⊆ {q : Pt | q.val default ∈ cotangentFrameDom C0 σ hSmooth c}) :
    Integrable (fun q => (((ArakelovOmegaMetric.residueMetric C σ hSmooth P A' hConnected).frameLogNorm
        C σ hSmooth P A' hConnected c q : ℝ) : ℂ) *
        (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A' t).val q)
      (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A') ∧
    (∫ q, (((ArakelovOmegaMetric.residueMetric C σ hSmooth P A' hConnected).frameLogNorm
        C σ hSmooth P A' hConnected c q : ℝ) : ℂ) *
        (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A' t).val q
      ∂complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A') =
      (2 * (complexFibreAnalyticGenus C0 σ hSmooth : ℂ)) *
          (∫ q, t.val q ∂complexFibreGlobalAreaMeasure C0 σ hSmooth
            (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreArakelovAreaDensity C0 σ hSmooth hbpf)) -
        ((2 / Measure.real (complexFibreGlobalAreaMeasure C0 σ hSmooth
            (SheafOfModules.unit C.X.ringCatSheaf) P A') univ : ℝ) : ℂ) *
          ∫ q, t.val q ∂complexFibreGlobalAreaMeasure C0 σ hSmooth
            (SheafOfModules.unit C.X.ringCatSheaf) P A' := by
  set Ac := complexFibreArakelovAreaDensity C0 σ hSmooth hbpf
  set ℓ := (ArakelovOmegaMetric.residueMetric C σ hSmooth P Ac hConnected).frameLogNorm
    C σ hSmooth P Ac hConnected c
  set ℓ' := (ArakelovOmegaMetric.residueMetric C σ hSmooth P A' hConnected).frameLogNorm
    C σ hSmooth P A' hConnected c
  haveI : Nonempty Pt := ⟨c⟩
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C0 σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) P Ac
  have hV1 : Measure.real (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac) univ = 1 := arakelovArakelovArea_real_univ C σ hSmooth P hbpf
  have hadm := arakelovOmegaResidueMetric_framed_admissibleOfDegree' C σ hSmooth P hConnected hbpf
    (arakelovGreenDiagonalRegularization_holds C σ hSmooth P Ac hConnected)
    (arakelovGreenBergmanIdentity_holds C σ hSmooth P Ac hConnected) c t ht
  change Integrable (fun q => ((ℓ q : ℝ) : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q) (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac) ∧
    (∫ q, ((ℓ q : ℝ) : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q ∂(complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac)) = _ at hadm
  obtain ⟨φ, hφ⟩ := densityPoisson_exists C0 σ hSmooth Ac A' P hConnected
  set κ := (talkConst C0 σ hSmooth P Ac A' φ).re
  have hφv : ∀ q, φ.val q = ((φ.val q).re : ℂ) := fun q => Complex.ext rfl (by simp [hφ.real q])
  have hpt : ∀ q, ((ℓ' q : ℝ) : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q =
      ((ℓ q : ℝ) : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q + ((-2 : ℂ) * (φ.val q * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q) +
        (κ : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q) := by
    intro q
    have h := frameLogNorm_change C σ hSmooth P Ac A' hConnected φ hφ c q
    change ℓ' q = ℓ q + _ at h
    rw [h]
    split_ifs with hq
    · rw [show φ.val q * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q = ((φ.val q).re : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q by rw [← hφv q]]
      push_cast; ring
    · have h0 : (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q = 0 :=
        arakelovFaltingsLaplacian_eq_zero_of_notMem_tsupport t q fun h' => hq (ht h')
      rw [h0]; ring
  have hcont : ∀ f : complexFibreSmoothScalarSubmodule C0 σ hSmooth, Continuous f.val :=
    complexFibreSmoothScalar_continuous C0 σ hSmooth
  have hint : ∀ f : Pt → ℂ, Continuous f → Integrable f (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac) := fun f hf =>
    complexFibreGlobalAreaMeasure_integrable C0 σ hSmooth _ P Ac f hf
  have hI2 : Integrable (fun q => φ.val q * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q) (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac) := hint _ ((hcont φ).mul (hcont _))
  have hI3 : Integrable (fun q => (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q) (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac) := hint _ (hcont _)
  have hIc : Integrable (fun q => ((ℓ' q : ℝ) : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q) (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac) := by
    simp_rw [hpt]
    exact hadm.1.add ((hI2.const_mul _).add (hI3.const_mul _))
  refine ⟨?_, ?_⟩
  · rw [show (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A') = (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac).withDensity (fun p => (densityRatioNN C0 σ hSmooth Ac A' p : ℝ≥0∞)) from
      densityRatio_measure C0 σ hSmooth Ac A' P, integrable_withDensity_iff_integrable_smul
      (densityRatioNN_measurable C0 σ hSmooth Ac A')]
    refine hIc.congr (Eventually.of_forall fun q => ?_)
    beta_reduce
    change _ = (densityRatioNN C0 σ hSmooth Ac A' q) • _
    rw [NNReal.smul_def, Complex.real_smul, densityRatio_faltingsLaplacian C0 σ hSmooth Ac A' t q]
    change _ = ((densityRatio C0 σ hSmooth Ac A' q : ℝ) : ℂ) * _
    ring
  · rw [show (∫ q, ((ℓ' q : ℝ) : ℂ) *
          (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A' t).val q ∂(complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A')) =
        ∫ q, ((ℓ' q : ℝ) : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q ∂(complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac) from
      densityRatio_laplacian_pairing C0 σ hSmooth Ac A' P t _]
    simp_rw [hpt]
    have hJ : Integrable (fun q => (-2 : ℂ) * (φ.val q *
        (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q) +
        (κ : ℂ) * (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac t).val q)
        (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac) :=
      (hI2.const_mul _).add (hI3.const_mul _)
    rw [integral_add hadm.1 hJ,
      integral_add (hI2.const_mul _) (hI3.const_mul _), integral_const_mul, integral_const_mul,
      hadm.2, complexFibreSmoothScalarFaltingsLaplacian_integral_zero C0 σ hSmooth P Ac t,
      complexFibreSmoothScalarFaltingsLaplacian_real_bilinear C0 σ hSmooth P Ac φ t hφ.real
        (fun q => by rw [hφ.eq q, Complex.ofReal_im])]
    have hLφ : (fun q => (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac φ).val q * t.val q) = fun q =>
        ((Measure.real (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A') univ)⁻¹ : ℂ) * ((densityRatio C0 σ hSmooth Ac A' q : ℂ) * t.val q) -
          ((Measure.real (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac) univ)⁻¹ : ℂ) * t.val q := by
      funext q
      change (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth Ac φ).val q * t.val q = _
      rw [hφ.eq q]; push_cast; ring
    have hrt : Integrable (fun q => (densityRatio C0 σ hSmooth Ac A' q : ℂ) * t.val q) (complexFibreGlobalAreaMeasure C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P Ac) :=
      hint _ ((Complex.continuous_ofReal.comp (densityRatio_continuous C0 σ hSmooth Ac A')).mul
        (hcont t))
    rw [hLφ, integral_sub (hrt.const_mul _) ((hint _ (hcont t)).const_mul _), integral_const_mul,
      integral_const_mul, ← densityRatio_integral C0 σ hSmooth Ac A' P t.val, hV1]
    push_cast
    ring

end ArithCoh.FaltingsTalk
