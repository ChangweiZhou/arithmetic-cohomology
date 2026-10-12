module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarFormalAdjoint

/-! A genuine chart-invariant scalar-form energy density. The squared original
form coefficient and the actual area weight have the same Jacobian law. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology ComplexConjugate
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarFormEnergyCoefficientTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf))

/-- The actual scalar energy per unit geometric area in an original chart. -/
def complexFibreScalarFormEnergyCoefficient
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ) : ℂ :=
  (A.weight i z : ℂ)⁻¹ *
    (Complex.normSq (complexFibreOriginalScalarFormCoefficient C σ hSmooth form i z) : ℂ)

theorem complexFibreScalarFormEnergyCoefficient_smooth
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) :
    ContDiffOn ℝ ∞ (complexFibreScalarFormEnergyCoefficient C σ hSmooth A form i)
      (complexFibreLineFrameChart C σ hSmooth O i).target := by
  have ha := complexFibreOriginalScalarFormCoefficient_smooth C σ hSmooth form i
  unfold complexFibreScalarFormEnergyCoefficient
  simp only [Complex.normSq_eq_conj_mul_self]
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn (A.smooth i)).inv
    (fun z hz => Complex.ofReal_ne_zero.mpr (A.positive i z hz).ne')).mul
    ((Complex.conjCLE.contDiff.comp_contDiffOn ha).mul ha)

theorem complexFibreScalarFormEnergyCoefficient_transition
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i j : ComplexFibreLineFrameChartIndex C σ O) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O j)).source) :
    complexFibreScalarFormEnergyCoefficient C σ hSmooth A form i z =
      complexFibreScalarFormEnergyCoefficient C σ hSmooth A form j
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
  unfold complexFibreScalarFormEnergyCoefficient
  rw [complexFibreOriginalScalarFormCoefficient_transition C σ hSmooth form i j hz,
    A.transition i j z hz]
  simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, Complex.ofReal_mul,
    mul_inv_rev]
  field_simp [hJ, hA]

theorem complexFibreScalarFormEnergyCoefficient_eq_real
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ) :
    complexFibreScalarFormEnergyCoefficient C σ hSmooth A form i z =
      ((Complex.normSq (complexFibreOriginalScalarFormCoefficient C σ hSmooth form i z) /
        A.weight i z : ℝ) : ℂ) := by
  simp only [complexFibreScalarFormEnergyCoefficient, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

theorem complexFibreScalarFormEnergyCoefficient_re_nonneg
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    0 ≤ (complexFibreScalarFormEnergyCoefficient C σ hSmooth A form i z).re := by
  rw [complexFibreScalarFormEnergyCoefficient_eq_real, Complex.ofReal_re]
  exact div_nonneg (Complex.normSq_nonneg _) (A.positive i z hz).le

end ArithCoh.Archimedean
