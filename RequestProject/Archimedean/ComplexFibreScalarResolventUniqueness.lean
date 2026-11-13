module

public import RequestProject.Archimedean.ComplexFibreScalarWeakResolvent

/-!
# Uniqueness of the actual shifted scalar equation

Positivity of the independently defined scalar dbar-adjoint composition proves
that every solution in its actual domain is the constructed compact resolvent
solution. The proof uses the difference of the two genuine domain elements;
no domain or uniqueness assumption is supplied as an interface.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance scalarResolventUniquenessPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance scalarResolventUniquenessPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance scalarResolventUniquenessPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "L" => complexFibreScalarPositiveDbar C σ hSmooth P A
local notation "R" => complexFibreScalarWeakResolvent C σ hSmooth P A

/-- Uniqueness for the genuine unbounded shifted scalar equation. -/
theorem complexFibreScalarWeakResolvent_shiftedEquation_unique
    (f : E) (u : (L).domain) (hu : (u : E) + L u = f) :
    (u : E) = R f := by
  let r : (L).domain :=
    ⟨R f, complexFibreScalarWeakResolvent_mem_positiveDomain C σ hSmooth P A f⟩
  let v : (L).domain := u - r
  have hr : R f + L r = f :=
    complexFibreScalarWeakResolvent_shiftedEquation C σ hSmooth P A f
  have hv : (v : E) + L v = 0 := by
    change ((u : E) - R f) + L (u - r) = 0
    rw [LinearPMap.map_sub]
    calc
      _ = ((u : E) + L u) - (R f + L r) := by abel
      _ = 0 := by rw [hu, hr, sub_self]
  have hLv : L v = -(v : E) := by
    calc
      _ = ((v : E) + L v) - (v : E) := by abel
      _ = _ := by rw [hv, zero_sub]
  have hn := complexFibreScalarPositiveDbar_nonneg C σ hSmooth P A v
  have he : (⟪(v : E), L v⟫_ℂ).re = -‖(v : E)‖ ^ 2 := by
    rw [hLv, inner_neg_right, Complex.neg_re]
    exact congrArg Neg.neg (inner_self_eq_norm_sq (𝕜 := ℂ) (v : E))
  rw [he] at hn
  have hsq : ‖(v : E)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(v : E)‖]
  have hz : (v : E) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  change (u : E) - R f = 0 at hz
  exact sub_eq_zero.mp hz

/-- Existence and uniqueness on the full actual scalar L2 forcing space,
with the genuine positive-operator domain retained in the solution type. -/
theorem complexFibreScalarWeakResolvent_shiftedEquation_existsUnique (f : E) :
    ∃! u : (L).domain, (u : E) + L u = f := by
  refine ⟨⟨R f, complexFibreScalarWeakResolvent_mem_positiveDomain C σ hSmooth P A f⟩,
    complexFibreScalarWeakResolvent_shiftedEquation C σ hSmooth P A f, ?_⟩
  intro u hu
  exact Subtype.ext (complexFibreScalarWeakResolvent_shiftedEquation_unique C σ hSmooth P A f u hu)

end ArithCoh.Archimedean
