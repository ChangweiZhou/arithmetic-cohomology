module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarAdjointDomain
public import RequestProject.Archimedean.ChartWirtingerLaplacian

/-!
# The actual smooth scalar positive Laplacian and Faltings factor

The genuine global smooth scalar obtained by applying the proved formal
adjoint to the original scalar dbar represents the independently defined
closed positive operator on its proved smooth domain. Its value in every
original frame chart is exactly `-(4 A)⁻¹ Δ_E`. Scaling this actual action
by `2/π` gives exactly `-(2π A)⁻¹ Δ_E`.

Pointwise assertions concern the constructed smooth representative, never
an arbitrarily chosen representative of an L2 class. The area density is
arbitrary and genuinely smooth positive. No canonical-area identification,
connectedness, kernel description, Green inverse, or singularity is claimed.
The imported smooth-domain proof retains its publication-held chart-test
decomposition dependency.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothScalarLaplacianPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance smoothScalarLaplacianPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance smoothScalarLaplacianPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- The coefficient of the original scalar dbar is the literal half-normalized
Wirtinger derivative on each actual original chart target. -/
theorem complexFibreOriginalScalarFormCoefficient_dbar
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreOriginalScalarFormCoefficient C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth f) i z =
      localDbar (complexFibreScalarInChart C σ hSmooth f.val i.center) z := by
  classical
  rw [complexFibreOriginalScalarFormCoefficient, dif_pos hz]
  change localDbar (complexFibreScalarInChart C σ hSmooth f.val i.center) z *
    star (1 : ℂ) = _
  simp only [star_one, mul_one]

/-- Equality on the open chart, rather than a pointwise substitution under
the derivative, identifies the actual differentiated form coefficient. -/
theorem complexFibreOriginalScalarFormCoefficient_dpartial_dbar
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    localDpartial (complexFibreOriginalScalarFormCoefficient C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth f) i) z =
      localDpartial (localDbar
        (complexFibreScalarInChart C σ hSmooth f.val i.center)) z := by
  have heq : complexFibreOriginalScalarFormCoefficient C σ hSmooth
      (complexFibreGlobalScalarDbar C σ hSmooth f) i =ᶠ[𝓝 z]
      localDbar (complexFibreScalarInChart C σ hSmooth f.val i.center) := by
    filter_upwards [(complexFibreLineFrameChart C σ hSmooth O i).open_target.mem_nhds hz]
      with w hw
    exact complexFibreOriginalScalarFormCoefficient_dbar C σ hSmooth f i w hw
  unfold localDpartial
  rw [heq.fderiv_eq]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

/-- A genuine original global smooth scalar, constructed from the original
scalar differential and its already proved area-normalized formal adjoint. -/
def complexFibreSmoothScalarLaplacian
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarSubmodule C σ hSmooth :=
  complexFibreSmoothScalarFormalAdjoint C σ hSmooth A
    (complexFibreGlobalScalarDbar C σ hSmooth f)

/-- The literal Hessian-trace expression in every original chart, with the
factor `1/4` deduced from actual second-derivative symmetry. -/
theorem complexFibreSmoothScalarLaplacian_in_chart
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreScalarInChart C σ hSmooth
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val i.center z =
      -(4 * (A.weight i z : ℂ))⁻¹ *
        localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val i.center) z := by
  have hf : ContDiffAt ℝ 2
      (complexFibreScalarInChart C σ hSmooth f.val i.center) z :=
    (complexFibreScalarInChart_contDiffAt C σ hSmooth f.val i.center z
      f.property hz.1).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  rw [complexFibreSmoothScalarLaplacian,
    complexFibreSmoothScalarFormalAdjoint_in_chart C σ hSmooth A _ i z hz]
  unfold complexFibreScalarFormalAdjointCoefficient
  rw [complexFibreOriginalScalarFormCoefficient_dpartial_dbar C σ hSmooth f i z hz,
    localDpartial_localDbar_eq_quarter_laplacian hf]
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring

/-- Faltings' positive normalization for this explicit smooth positive area.
The definition makes no assertion that the area is the canonical probability
measure from holomorphic differentials. -/
def complexFibreSmoothScalarFaltingsLaplacian
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarSubmodule C σ hSmooth :=
  (2 / (Real.pi : ℂ)) • complexFibreSmoothScalarLaplacian C σ hSmooth A f

/-- Exact Faltings coefficient `-(2π A)⁻¹` on the literal original charts. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_in_chart
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreScalarInChart C σ hSmooth
        (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A f).val i.center z =
      -(2 * (Real.pi : ℂ) * (A.weight i z : ℂ))⁻¹ *
        localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val i.center) z := by
  change (2 / (Real.pi : ℂ)) * complexFibreScalarInChart C σ hSmooth
    (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val i.center z = _
  rw [complexFibreSmoothScalarLaplacian_in_chart C σ hSmooth A f i z hz]
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring

local notation "Lscalar" => complexFibreScalarPositiveDbar C σ hSmooth P A
local notation "J" => complexFibreSmoothScalarToAreaL2 C σ hSmooth P A

/-- The independently defined genuine T* T acts by the explicit smooth
Laplacian. The domain witness is proved, not supplied as a premise. -/
theorem complexFibreScalarPositiveDbar_smooth_laplacian
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Lscalar ⟨J f,
      complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A f⟩ =
      J (complexFibreSmoothScalarLaplacian C σ hSmooth A f) :=
  complexFibreScalarPositiveDbar_onSmooth C σ hSmooth P A f

/-- Exact scaling of the actual positive operator on its proved smooth
domain; its smooth representative has the coefficient stated above. -/
theorem complexFibreScalarPositiveDbar_smooth_faltings
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (2 / (Real.pi : ℂ)) • Lscalar ⟨J f,
      complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A f⟩ =
      J (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A f) := by
  rw [complexFibreScalarPositiveDbar_smooth_laplacian,
    complexFibreSmoothScalarFaltingsLaplacian, map_smul]

/-- A single concrete endpoint retains both the actual operator/domain and
the pointwise chart expression of its genuine global smooth representative. -/
theorem complexFibreScalarPositiveDbar_smooth_chart_action
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Lscalar ⟨J f,
        complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A f⟩ =
        J (complexFibreSmoothScalarLaplacian C σ hSmooth A f) ∧
      ∀ (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ),
        z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target →
        complexFibreScalarInChart C σ hSmooth
            (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val i.center z =
          -(4 * (A.weight i z : ℂ))⁻¹ *
            localEuclideanLaplacian
              (complexFibreScalarInChart C σ hSmooth f.val i.center) z :=
  ⟨complexFibreScalarPositiveDbar_smooth_laplacian C σ hSmooth P A f,
    complexFibreSmoothScalarLaplacian_in_chart C σ hSmooth A f⟩

end ArithCoh.Archimedean
