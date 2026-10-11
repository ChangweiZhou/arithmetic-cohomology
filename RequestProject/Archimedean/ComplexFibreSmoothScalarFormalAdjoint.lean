module

public import RequestProject.Archimedean.ChartScalarAdjointCovariance
public import RequestProject.Archimedean.ComplexFibreScalarFormPairing
public import RequestProject.Archimedean.ComplexFibreGlobalChartTestFormPairing

/-!
# The actual globally smooth scalar formal adjoint

For every genuine coherent smooth scalar (0,1)-form, its original coefficient
has the anti-holomorphic transition law. Its partial derivative therefore has
the area Jacobian law. Dividing by the actual smooth positive area produces a
genuine global smooth scalar through the existing unit-frame reconstruction.
Hilbert-adjoint domain membership is a later integration-by-parts theorem.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarFormalAdjointPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The literal zero-extended scalar coefficient is smooth on its chart. -/
theorem complexFibreOriginalScalarFormCoefficient_smooth
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) :
    ContDiffOn ℝ ∞ (complexFibreOriginalScalarFormCoefficient C σ hSmooth form i)
      (complexFibreLineFrameChart C σ hSmooth O i).target := by
  classical
  obtain ⟨F, hF, heq⟩ := form.property.1 i.center
  apply ((hF.mono (fun _ hz => hz.1)).clm_apply
    (contDiffOn_const (c := (1 : ℂ)))).congr
  intro z hz
  rw [complexFibreOriginalScalarFormCoefficient, dif_pos hz]
  exact (congrArg (fun d : ℂ →L[ℝ] ℂ => d 1) (heq ⟨z, hz.1⟩)).symm

/-- Unit cancellation removes only the line transition; the actual conjugate
coordinate derivative is retained. -/
theorem complexFibreOriginalScalarFormCoefficient_transition
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i j : ComplexFibreLineFrameChartIndex C σ O) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O j)).source) :
    complexFibreOriginalScalarFormCoefficient C σ hSmooth form i z =
      complexFibreOriginalScalarFormCoefficient C σ hSmooth form j
        (((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth O j)) z) *
        star (deriv ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth O j)) z) := by
  have h := complexFibreOriginalFormCoefficient_transition C σ hSmooth O
    (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form) i j hz
  simp only [complexFibreOriginalFormCoefficient_scalar] at h
  apply mul_left_cancel₀ (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz.1)
  calc
    _ = _ := h
    _ = _ := by
      rw [complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth i j z hz]
      ring

/-- The true derivative of every original scalar form coefficient obeys the
same norm-square Jacobian law as the geometric area density. -/
theorem complexFibreOriginalScalarFormCoefficient_dpartial_transition
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i j : ComplexFibreLineFrameChartIndex C σ O) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O j)).source) :
    localDpartial (complexFibreOriginalScalarFormCoefficient C σ hSmooth form i) z =
      (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth O j)) z) : ℂ) *
      localDpartial (complexFibreOriginalScalarFormCoefficient C σ hSmooth form j)
        (((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth O j)) z) := by
  let φ := complexFibreLineFrameChart C σ hSmooth O
  let T := (φ i).symm.trans (φ j)
  let a := complexFibreOriginalScalarFormCoefficient C σ hSmooth form
  have heq : a i =ᶠ[𝓝 z] (fun w => a j (T w) * star (deriv T w)) := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw
    exact complexFibreOriginalScalarFormCoefficient_transition C σ hSmooth form i j hw
  have hd : DifferentiableAt ℝ (a j) (T z) :=
    ((complexFibreOriginalScalarFormCoefficient_smooth C σ hSmooth form j).contDiffAt
      ((φ j).open_target.mem_nhds ((φ j).map_source hz.2))).differentiableAt (by simp)
  have hT : AnalyticAt ℂ T z :=
    complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O i j z hz
  change localDpartial (a i) z = _
  calc
    _ = localDpartial (fun w => a j (T w) * star (deriv T w)) z := by
      unfold localDpartial
      rw [heq.fderiv_eq]
    _ = _ := localDpartial_comp_mul_conj_deriv_of_analyticAt hd hT

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf))

/-- The scalar formal adjoint has the original sign and area factor. -/
def complexFibreScalarFormalAdjointCoefficient
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ) : ℂ :=
  -((A.weight i z : ℂ)⁻¹) *
    localDpartial (complexFibreOriginalScalarFormCoefficient C σ hSmooth form i) z

theorem complexFibreScalarFormalAdjointCoefficient_smooth
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) :
    ContDiffOn ℝ ∞ (complexFibreScalarFormalAdjointCoefficient C σ hSmooth A form i)
      (complexFibreLineFrameChart C σ hSmooth O i).target := by
  let Ω := (complexFibreLineFrameChart C σ hSmooth O i).target
  have ha := complexFibreOriginalScalarFormCoefficient_smooth C σ hSmooth form i
  have hd : ContDiffOn ℝ ∞
      (fderiv ℝ (complexFibreOriginalScalarFormCoefficient C σ hSmooth form i)) Ω := by
    intro z hz
    exact ((ha.contDiffAt ((complexFibreLineFrameChart C σ hSmooth O i).open_target.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hpartial : ContDiffOn ℝ ∞
      (localDpartial (complexFibreOriginalScalarFormCoefficient C σ hSmooth form i)) Ω :=
    contDiffOn_const.mul ((hd.clm_apply contDiffOn_const).sub
      (contDiffOn_const.mul (hd.clm_apply contDiffOn_const)))
  exact (((Complex.ofRealCLM.contDiff.comp_contDiffOn (A.smooth i)).inv
    (fun z hz => Complex.ofReal_ne_zero.mpr (A.positive i z hz).ne')).neg).mul hpartial

theorem complexFibreScalarFormalAdjointCoefficient_transition
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i j : ComplexFibreLineFrameChartIndex C σ O) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O j)).source) :
    complexFibreScalarFormalAdjointCoefficient C σ hSmooth A form i z =
      complexFibreScalarFormalAdjointCoefficient C σ hSmooth A form j
        (((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth O j)) z) := by
  have hJ : (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O j)) z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr
      (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth O i j hz)).ne'
  have hA : (A.weight j (((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O j)) z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (A.positive j _
      ((complexFibreLineFrameChart C σ hSmooth O j).map_source hz.2)).ne'
  unfold complexFibreScalarFormalAdjointCoefficient
  rw [complexFibreOriginalScalarFormCoefficient_dpartial_transition C σ hSmooth form i j hz,
    A.transition i j z hz, Complex.ofReal_mul, mul_inv_rev]
  field_simp [hJ, hA]
  <;> ring

/-- Coherent smooth unit-line coefficients are produced from the genuine
area-normalized partial derivative, with no supplied scalar smoothness premise. -/
def complexFibreScalarFormalAdjointUnitCore
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreSmoothLineZeroSubmodule C σ hSmooth O := by
  refine ⟨fun i z => complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val *
    complexFibreScalarFormalAdjointCoefficient C σ hSmooth A form i z.val, ?_⟩
  constructor
  · intro i
    refine ⟨fun z => complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
      complexFibreScalarFormalAdjointCoefficient C σ hSmooth A form i z, ?_, fun _ => rfl⟩
    exact (((complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i).contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ).mul
      (complexFibreScalarFormalAdjointCoefficient_smooth C σ hSmooth A form i)
  · intro i j z hz
    change complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
      complexFibreScalarFormalAdjointCoefficient C σ hSmooth A form i z = _
    rw [complexFibreScalarFormalAdjointCoefficient_transition C σ hSmooth A form i j hz,
      complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth i j z hz]
    exact mul_assoc _ _ _

/-- The formal adjoint is an actual original global smooth scalar. -/
def complexFibreSmoothScalarFormalAdjoint
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreSmoothScalarSubmodule C σ hSmooth :=
  complexFibreUnitCoreToScalar C σ hSmooth
    (complexFibreScalarFormalAdjointUnitCore C σ hSmooth A form)

/-- Its literal scalar value in every original frame chart is the actual
negative area-normalized partial derivative of the original form coefficient. -/
theorem complexFibreSmoothScalarFormalAdjoint_in_chart
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreScalarInChart C σ hSmooth
      (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A form).val i.center z =
      complexFibreScalarFormalAdjointCoefficient C σ hSmooth A form i z := by
  have h := congrArg (fun s : complexFibreSmoothLineZeroSubmodule C σ hSmooth O =>
    s.val i ⟨z, hz⟩) (complexFibreUnitCoreToScalar_rightInverse C σ hSmooth
      (complexFibreScalarFormalAdjointUnitCore C σ hSmooth A form))
  change complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
      complexFibreScalarInChart C σ hSmooth
        (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A form).val i.center z =
    complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
      complexFibreScalarFormalAdjointCoefficient C σ hSmooth A form i z at h
  exact mul_left_cancel₀ (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz) h

end ArithCoh.Archimedean
