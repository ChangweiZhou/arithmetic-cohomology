module

public import RequestProject.Archimedean.ComplexFibreCanonicalScalarPairing
public import RequestProject.Archimedean.ComplexFibreGlobalAreaIntegral
public import RequestProject.Archimedean.ComplexFibreLineL2Completion
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Original unit-line energy in the genuine scalar L2 space

The target is Mathlib's actual L2 of the constructed Borel measure on the
original geometric curve. The original integrated pairing is identified
with its scalar integral, and the original smooth unit-line energy space
embeds complex-linearly and isometrically. Neither density nor surjectivity
onto the full scalar L2 space is assumed or asserted here. The density A
remains explicit, without identifying it with Faltings' canonical measure.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

theorem complexFibreSmoothScalar_continuous
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) : Continuous f.val := by
  letI := complexFibreChartedSpace C σ hSmooth
  exact f.property.continuous

/-- The actual unit-line integrated pairing is the scalar integral over
the actual complex fibre, with no chart-sum compatibility assumption. -/
theorem complexFibreIntegratedLinePairing_global_scalar
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreIntegratedLinePairing C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth)
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g) =
        ∫ p, star (f.val p) * g.val p
          ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A := by
  rw [complexFibreIntegratedLinePairing_scalar,
    complexFibreGlobalAreaMeasure_integral_complex C σ hSmooth O P A
      (fun p => star (f.val p) * g.val p)
      ((complexFibreSmoothScalar_continuous C σ hSmooth f).star.mul
        (complexFibreSmoothScalar_continuous C σ hSmooth g))]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [Complex.real_smul]
  ring

/-- Every original global smooth scalar defines a genuine scalar L2 class. -/
theorem complexFibreSmoothScalar_memLp
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    MemLp f.val 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) := by
  letI := complexRationalPoint_compactSpace C σ
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  exact (complexFibreSmoothScalar_continuous C σ hSmooth f).memLp_of_hasCompactSupport
    (isClosed_tsupport f.val).isCompact

/-- The canonical a.e. class map, using the actual global Borel measure. -/
def complexFibreSmoothScalarToAreaL2 :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℂ]
      Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) where
  toFun f := (complexFibreSmoothScalar_memLp C σ hSmooth P A f).toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem complexFibreSmoothScalarToAreaL2_ae
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f =ᵐ[
      complexFibreGlobalAreaMeasure C σ hSmooth O P A] f.val :=
  (complexFibreSmoothScalar_memLp C σ hSmooth P A f).coeFn_toLp

theorem complexFibreSmoothScalarToAreaL2_inner
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ⟪complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f,
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A g⟫_ℂ =
      complexFibreIntegratedLinePairing C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth)
        (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)
        (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g) := by
  rw [L2.inner_def, complexFibreIntegratedLinePairing_global_scalar]
  apply integral_congr_ae
  filter_upwards [complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A f,
    complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A g] with p hf hg
  rw [hf, hg, RCLike.inner_apply']
  rfl

/-- Evaluation of an original smooth unit-line energy section as its
actual global scalar L2 class. -/
def complexFibreUnitEnergyToScalarAreaL2 :
    ComplexFibreLineEnergySection C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth) →ₗ[ℂ]
        Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) :=
  (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A).comp
    ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm.toLinearMap.comp
      (complexFibreLineEnergySectionEquiv C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth)).toLinearMap)

/-- The original energy norm is the genuine scalar L2 norm. -/
def complexFibreUnitEnergyScalarAreaL2Isometry :
    ComplexFibreLineEnergySection C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth) →ₗᵢ[ℂ]
        Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) :=
  (complexFibreUnitEnergyToScalarAreaL2 C σ hSmooth P A).isometryOfInner (by
    intro s t
    change ⟪complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
        ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm
          (complexFibreLineEnergySectionEquiv C σ hSmooth O P A
            (complexFibreCanonicalUnitMetric C σ hSmooth) s)),
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
        ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm
          (complexFibreLineEnergySectionEquiv C σ hSmooth O P A
            (complexFibreCanonicalUnitMetric C σ hSmooth) t))⟫_ℂ = _
    rw [complexFibreSmoothScalarToAreaL2_inner,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      complexFibreLineEnergySection_inner])

end ArithCoh.Archimedean
