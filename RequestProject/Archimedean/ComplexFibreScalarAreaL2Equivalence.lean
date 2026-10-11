module

public import RequestProject.Archimedean.ComplexFibreScalarAreaL2Density
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The original unit-line completion is the full actual scalar area L2 space

The existing core isometry has genuinely dense range in the scalar Lp space.
The standard isometric extension therefore constructs a surjective complex
linear isometry from the original integrated unit-line completion to that
whole Lp space. Its values on the original smooth inputs are literal scalar
a.e. classes. This does not identify the arbitrary density `A` with the
canonical probability form or compare closed differential generators.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves
open scoped Topology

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

/-- The original integrated unit-line Hilbert completion is isometrically
identified with all of the actual scalar `Lp ℂ 2 μ[P,A]`. -/
def complexFibreUnitLineScalarAreaL2Equiv :
    ComplexFibreLineL2 C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth) ≃ₗᵢ[ℂ]
        Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) :=
  let e := complexFibreLineL2Embedding C σ hSmooth O P A
    (complexFibreCanonicalUnitMetric C σ hSmooth)
  let j := complexFibreUnitEnergyScalarAreaL2Isometry C σ hSmooth P A
  (LinearEquiv.refl ℂ _).extendOfIsometry e.toLinearMap j.toLinearMap
    (complexFibreLineL2Embedding_denseRange C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth))
    (complexFibreUnitEnergyScalarAreaL2Isometry_denseRange C σ hSmooth P A)
    (fun s => (j.norm_map s).trans (e.norm_map s).symm)

/-- The extension agrees exactly with the established core isometry. -/
theorem complexFibreUnitLineScalarAreaL2Equiv_coe
    (s : ComplexFibreLineEnergySection C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth)) :
    complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A
      (complexFibreLineL2Embedding C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth) s) =
          complexFibreUnitEnergyScalarAreaL2Isometry C σ hSmooth P A s :=
  (LinearEquiv.refl ℂ _).extendOfIsometry_eq
    (complexFibreLineL2Embedding C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth)).toLinearMap
    (complexFibreUnitEnergyScalarAreaL2Isometry C σ hSmooth P A).toLinearMap
    (complexFibreLineL2Embedding_denseRange C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth))
    (complexFibreUnitEnergyScalarAreaL2Isometry_denseRange C σ hSmooth P A)
    (fun x => ((complexFibreUnitEnergyScalarAreaL2Isometry C σ hSmooth P A).norm_map x).trans
      ((complexFibreLineL2Embedding C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth)).norm_map x).symm) s

/-- A genuine smooth scalar, inserted by the canonical unit, is sent to
its original a.e. class for the constructed area measure. -/
theorem complexFibreUnitLineScalarAreaL2Equiv_scalar
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A
      (complexFibreLineL2Embedding C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth)
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A
          (complexFibreCanonicalUnitMetric C σ hSmooth)).symm
            (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f))) =
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f := by
  rw [complexFibreUnitLineScalarAreaL2Equiv_coe]
  change complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
    ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm
      (complexFibreLineEnergySectionEquiv C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth)
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A
          (complexFibreCanonicalUnitMetric C σ hSmooth)).symm
            (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

/-- Surjectivity is onto the whole scalar Lp space, by the proved density
and isometric extension, not by the definition of a closed range subtype. -/
theorem complexFibreUnitLineScalarAreaL2Equiv_surjective :
    Function.Surjective (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A) :=
  (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).surjective

end ArithCoh.Archimedean
