module

public import RequestProject.Archimedean.ComplexFibreScalarFormL2Completion
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Isometric equivalence of genuine scalar and unit-line form completions

The coefficient-level unit equivalence preserves the independently defined
scalar integral norm and has dense smooth embeddings in both completions.
Its isometric extension has exact agreement on every original scalar form.
The scalar target is a coherent-form Hilbert completion, not a newly asserted
intrinsic cotangent-bundle Lp realization.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf))

/-- The actual completion embedding on the already named scalar energy
carrier, retaining its established group and module instances. -/
def complexFibreScalarUnitFormL2SourceMap :
    ComplexFibreScalarFormEnergySection C σ hSmooth P →ₗ[ℂ]
      ComplexFibreScalarFormL2 C σ hSmooth P :=
  (complexFibreScalarFormL2Embedding C σ hSmooth P).toLinearMap

/-- The genuine scalar/unit comparison on the named scalar energy carrier. -/
def complexFibreScalarUnitFormL2TargetMap :
    ComplexFibreScalarFormEnergySection C σ hSmooth P →ₗ[ℂ]
      ComplexFibreFormL2 C σ hSmooth O P (complexFibreCanonicalUnitMetric C σ hSmooth) :=
  (complexFibreScalarFormToUnitL2 C σ hSmooth P).comp
    (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P).symm.toLinearMap

theorem complexFibreScalarUnitFormL2SourceMap_ofSmooth
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreScalarUnitFormL2SourceMap C σ hSmooth P
        (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P form) =
      complexFibreSmoothScalarFormToL2 C σ hSmooth P form := rfl

theorem complexFibreScalarUnitFormL2TargetMap_ofSmooth
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreScalarUnitFormL2TargetMap C σ hSmooth P
        (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P form) =
      complexFibreScalarFormToUnitL2 C σ hSmooth P form := by
  change complexFibreScalarFormToUnitL2 C σ hSmooth P
      ((complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P).symm
        (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P form)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem complexFibreScalarUnitFormL2SourceMap_denseRange :
    DenseRange (complexFibreScalarUnitFormL2SourceMap C σ hSmooth P) :=
  complexFibreScalarFormL2Embedding_denseRange C σ hSmooth P

/-- The genuine smooth core equivalence proves density of the target map;
there is no density premise in the completion construction. -/
theorem complexFibreScalarUnitFormL2TargetMap_denseRange :
    DenseRange (complexFibreScalarUnitFormL2TargetMap C σ hSmooth P) := by
  apply (complexFibreSmoothFormToL2_denseRange C σ hSmooth O P
    (complexFibreCanonicalUnitMetric C σ hSmooth)).mono
  rintro y ⟨form, rfl⟩
  obtain ⟨scalar, rfl⟩ := (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth).surjective form
  refine ⟨complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P scalar, ?_⟩
  exact complexFibreScalarUnitFormL2TargetMap_ofSmooth C σ hSmooth P scalar

/-- The separately checked norm identity, now on the named energy carrier
used directly by the actual scalar completion. -/
theorem complexFibreScalarUnitFormL2CoreMaps_norm
    (form : ComplexFibreScalarFormEnergySection C σ hSmooth P) :
    ‖complexFibreScalarUnitFormL2TargetMap C σ hSmooth P form‖ =
      ‖complexFibreScalarUnitFormL2SourceMap C σ hSmooth P form‖ := by
  change ‖complexFibreScalarFormToUnitL2 C σ hSmooth P
      ((complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P).symm form)‖ =
    ‖complexFibreScalarFormL2Embedding C σ hSmooth P form‖
  rw [complexFibreScalarFormToUnitL2_norm]
  change ‖complexFibreScalarFormL2Embedding C σ hSmooth P
      (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P
        ((complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P).symm form))‖ = _
  rw [LinearEquiv.apply_symm_apply]

/-- Extend the genuine scalar/unit form comparison between their actual
Hilbert completions. Both maps use the established scalar energy carrier. -/
def complexFibreScalarUnitFormL2Equiv :
    ComplexFibreScalarFormL2 C σ hSmooth P ≃ₗᵢ[ℂ]
      ComplexFibreFormL2 C σ hSmooth O P (complexFibreCanonicalUnitMetric C σ hSmooth) :=
  (LinearEquiv.refl ℂ (ComplexFibreScalarFormEnergySection C σ hSmooth P)).extendOfIsometry
    (complexFibreScalarUnitFormL2SourceMap C σ hSmooth P)
    (complexFibreScalarUnitFormL2TargetMap C σ hSmooth P)
    (complexFibreScalarUnitFormL2SourceMap_denseRange C σ hSmooth P)
    (complexFibreScalarUnitFormL2TargetMap_denseRange C σ hSmooth P)
    (complexFibreScalarUnitFormL2CoreMaps_norm C σ hSmooth P)

/-- Exact agreement with the original coefficient-preserving form map on
all original smooth scalar forms. -/
theorem complexFibreScalarUnitFormL2Equiv_ofSmooth
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreScalarUnitFormL2Equiv C σ hSmooth P
      (complexFibreSmoothScalarFormToL2 C σ hSmooth P form) =
        complexFibreSmoothFormToL2 C σ hSmooth O P
          (complexFibreCanonicalUnitMetric C σ hSmooth)
          (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form) := by
  have h := (LinearEquiv.refl ℂ
      (ComplexFibreScalarFormEnergySection C σ hSmooth P)).extendOfIsometry_eq
    (complexFibreScalarUnitFormL2SourceMap C σ hSmooth P)
    (complexFibreScalarUnitFormL2TargetMap C σ hSmooth P)
    (complexFibreScalarUnitFormL2SourceMap_denseRange C σ hSmooth P)
    (complexFibreScalarUnitFormL2TargetMap_denseRange C σ hSmooth P)
    (complexFibreScalarUnitFormL2CoreMaps_norm C σ hSmooth P)
    (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P form)
  change complexFibreScalarUnitFormL2Equiv C σ hSmooth P
      (complexFibreScalarUnitFormL2SourceMap C σ hSmooth P
        (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P form)) =
    complexFibreScalarUnitFormL2TargetMap C σ hSmooth P
      (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P form) at h
  rw [complexFibreScalarUnitFormL2SourceMap_ofSmooth,
    complexFibreScalarUnitFormL2TargetMap_ofSmooth] at h
  exact h

/-- The image on smooth scalar dbar is the literal dbar form, represented
by the actual canonical unit; no completed differential is being defined. -/
theorem complexFibreScalarUnitFormL2Equiv_dbar
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarUnitFormL2Equiv C σ hSmooth P
      (complexFibreSmoothScalarFormToL2 C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth f)) =
      complexFibreSmoothFormToL2 C σ hSmooth O P
        (complexFibreCanonicalUnitMetric C σ hSmooth)
        ((complexFibreOpenLineOneTopEquiv C σ hSmooth O).symm
          (complexFibreGlobalLineDbar C σ hSmooth O
            (complexFibreScalarUnitCoreEquiv C σ hSmooth f))) := by
  rw [complexFibreScalarUnitFormL2Equiv_ofSmooth]
  apply congrArg (complexFibreSmoothFormToL2 C σ hSmooth O P
    (complexFibreCanonicalUnitMetric C σ hSmooth))
  change (complexFibreOpenLineOneTopEquiv C σ hSmooth O).symm
      (complexFibreScalarUnitFormCoreEquiv C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth f)) = _
  apply congrArg (complexFibreOpenLineOneTopEquiv C σ hSmooth O).symm
  exact congrArg (fun T => T f) (complexFibreScalarUnitFormCoreEquiv_dbar C σ hSmooth)

end ArithCoh.Archimedean
