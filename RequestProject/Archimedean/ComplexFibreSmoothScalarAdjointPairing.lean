module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarFormalAdjoint
public import RequestProject.Archimedean.ChartSmoothCoefficientAdjoint
public import RequestProject.Archimedean.ComplexFibreScalarFormCutoff
public import RequestProject.Archimedean.ComplexFibreGlobalChartTestDecomposition
public import RequestProject.Archimedean.ComplexFibreIntegratedGlobalGraph

/-!
# Genuine integration by parts for every original smooth scalar form

The actual compact chart test is divided by the genuine holomorphic unit.
The original metric cancels, compact-test integration by parts applies, and
its right-hand side is the literal area-normalized formal adjoint. The actual
finite chart-test decomposition and original smooth graph density then prove
the identity on the full closed graph. No pairing compatibility is assumed.

Source-preparation gate: the imported chart-test decomposition is the single
publication-held input from the accepted chart-Stokes checkpoint. This file
must not be published until that exact dependency is released or integrated.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology Distributions InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothScalarAdjointPairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local notation "J₀" => complexFibreLineL2Embedding C σ hSmooth O P A H
local notation "E₀" => complexFibreLineEnergySectionEquiv C σ hSmooth O P A H

/-- The quotient is a genuine compact chart test, and the holomorphic unit
contributes no dbar term on the original target. -/
theorem complexFibreScalarFormUnitDivisionTest_dbar (i : P.frames)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ))
    (z : ℂ) (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target) :
    localDbar (complexFibreScalarFormUnitDivisionTest C σ hSmooth P i t) z =
      localDbar t z * (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹ := by
  change localDbar (fun w => t w *
    (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val w)⁻¹) z = _
  have hu := (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i.val z hz).differentiableAt.hasDerivAt
  exact localDbar_mul_of_hasDerivAt
    ((t.contDiff.differentiable (by simp)).differentiableAt)
    (hu.inv (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i.val z hz))

/-- Actual global chart-test integration by parts, with the constructed
original smooth scalar as its right-hand side. -/
theorem complexFibreSmoothScalarForm_inner_globalChartTest_dbar
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : P.frames)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ)) :
    ⟪complexFibreSmoothFormToL2 C σ hSmooth O P H
        (complexFibreOpenLineDbar C σ hSmooth O ⊤
          (complexFibreGlobalChartTest C σ hSmooth O i.val t)),
      complexFibreSmoothFormToL2 C σ hSmooth O P H
        (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form)⟫_ℂ =
      ⟪J₀ ((E₀).symm (complexFibreGlobalChartTest C σ hSmooth O i.val t)),
        J₀ ((E₀).symm (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth
          (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A form)))⟫_ℂ := by
  classical
  let s := complexFibreScalarFormUnitDivisionTest C σ hSmooth P i t
  let u := complexFibreCanonicalUnitCoefficient C σ hSmooth i.val
  let c := complexFibreOriginalScalarFormCoefficient C σ hSmooth form i.val
  let q := complexFibreSmoothScalarFormalAdjoint C σ hSmooth A form
  have ht (z : ℂ)
      (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target) :
      t z = u z * s z := by
    rw [complexFibreScalarFormUnitDivisionTest_apply]
    change t z = u z * (t z * (u z)⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀
      (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i.val z hz), mul_one]
  have hd (z : ℂ)
      (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target) :
      localDbar t z = u z * localDbar s z := by
    rw [complexFibreScalarFormUnitDivisionTest_dbar C σ hSmooth P i t z hz]
    change localDbar t z = u z * (localDbar t z * (u z)⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀
      (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i.val z hz), mul_one]
  rw [complexFibreSmoothFormToL2_inner,
    complexFibreIntegratedFormPairing_globalChartTest_dbar,
    complexFibreLineL2Embedding_inner, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, complexFibreIntegratedLinePairing_globalChartTest]
  calc
    _ = ∫ z, star (localDbar s z) * c z := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [complexFibreOriginalFormCoefficient_scalar]
        by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target
        · rw [hd z hz]
          exact complexFibreCanonicalUnitMetric_scalar_pairing C σ hSmooth i.val z hz _ _
        · have hdt : localDbar t z = 0 := image_eq_zero_of_notMem_tsupport
            (fun hs => hz ((chartDbar _ t).tsupport_subset hs))
          have hds : localDbar s z = 0 := image_eq_zero_of_notMem_tsupport
            (fun hs => hz ((chartDbar _ s).tsupport_subset hs))
          simp only [hdt, hds, star_zero, mul_zero, zero_mul]
    _ = ∫ z, star (s z) * (-localDpartial c z) :=
      chartSmoothCoefficient_dbar_formalAdjoint s
        (complexFibreOriginalScalarFormCoefficient_smooth C σ hSmooth form i.val)
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target
        · rw [complexFibreScalarOpenUnitCore_coefficient C σ hSmooth q i.val z hz,
            ht z hz, Complex.ofReal_mul]
          have hq := complexFibreSmoothScalarFormalAdjoint_in_chart C σ hSmooth A form i.val z hz
          change q.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) =
            -((A.weight i.val z : ℂ)⁻¹) * localDpartial c z at hq
          calc
            _ = (A.weight i.val z : ℂ) * (star (s z) *
                q.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) := by
              rw [hq]
              have hA : (A.weight i.val z : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (A.positive i.val z hz).ne'
              field_simp [hA]
            _ = _ := by
              rw [← complexFibreCanonicalUnitMetric_scalar_pairing C σ hSmooth i.val z hz
                (s z) (q.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z))]
              ring
        · have htz : t z = 0 := image_eq_zero_of_notMem_tsupport
            (fun hs => hz (t.tsupport_subset hs))
          have hsz : s z = 0 := image_eq_zero_of_notMem_tsupport
            (fun hs => hz (s.tsupport_subset hs))
          simp only [htz, hsz, star_zero, mul_zero, zero_mul]

/-- The actual finite decomposition proves the pairing identity for every
original smooth line section against the scalar form, without extra data. -/
theorem complexFibreSmoothScalarForm_inner_dbar
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤) :
    ⟪complexFibreSmoothFormToL2 C σ hSmooth O P H
        (complexFibreOpenLineDbar C σ hSmooth O ⊤ f),
      complexFibreSmoothFormToL2 C σ hSmooth O P H
        (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form)⟫_ℂ =
      ⟪J₀ ((E₀).symm f),
        J₀ ((E₀).symm (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth
          (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A form)))⟫_ℂ := by
  classical
  conv_lhs =>
    rw [← complexFibreOpenLineDbar_globalChartTest_partition_sum C σ hSmooth O P f]
  conv_rhs =>
    rw [← complexFibreGlobalChartTest_partition_sum C σ hSmooth O P f]
  simp only [map_sum, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  exact complexFibreSmoothScalarForm_inner_globalChartTest_dbar C σ hSmooth P A form i
    (complexFibrePartitionCoefficientTest C σ hSmooth O P i f)

/-- Genuine smooth graph density extends the proved geometric identity to
both coordinates of every element of the actual closed Dolbeault graph. -/
theorem complexFibreSmoothScalarForm_inner_graphDerivative
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) (g : G) :
    ⟪D g, complexFibreSmoothFormToL2 C σ hSmooth O P H
        (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form)⟫_ℂ =
      ⟪J g, J₀ ((E₀).symm (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth
        (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A form)))⟫_ℂ := by
  let eta := complexFibreSmoothFormToL2 C σ hSmooth O P H
    (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form)
  let q := J₀ ((E₀).symm (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth
    (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A form)))
  have heq : (fun x : G => ⟪D x, eta⟫_ℂ) = fun x : G => ⟪J x, q⟫_ℂ := by
    apply (complexFibreIntegratedGlobalGraphOfSmooth_denseRange C σ hSmooth O P A H).equalizer
      ((D).continuous.inner continuous_const) ((J).continuous.inner continuous_const)
    funext f
    change ⟪complexFibreSmoothFormToL2 C σ hSmooth O P H
        (complexFibreOpenLineDbar C σ hSmooth O ⊤ ((E₀) f)), eta⟫_ℂ = ⟪J₀ f, q⟫_ℂ
    simpa only [LinearEquiv.symm_apply_apply] using
      complexFibreSmoothScalarForm_inner_dbar C σ hSmooth P A form ((E₀) f)
  exact congrFun heq g

end ArithCoh.Archimedean
