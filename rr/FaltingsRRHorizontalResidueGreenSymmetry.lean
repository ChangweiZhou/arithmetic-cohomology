import FaltingsRRActualResiduePointGreenCore
import FaltingsRRActualCanonicalResidueGreenProduct

/-! N4 of FRR_ARCH_HALF_PLAN (Phase A1): the product over the support of
Codex's other-support Green factors is V⁻², with V the unit ordered Green
factor of `primeHorizontalOrderedPoints`. This is a reindexing of the
existing `actualRRResidueOtherGreenProduct_eq_unitFactor` (which uses Green
reciprocity `complexFibreMultiplicativeGreen_reciprocity`). -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open scoped TensorProduct Classical
local macro "greenSymNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] coordinateAlgebra
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance greenSymGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance greenSymGenericFinite :
    FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance greenSymGenericSeparable :
    Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E
local instance greenSymTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
local notation "G" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth
  P A hConnected

/-- Each other-support factor as a full product with the diagonal set to 1. -/
theorem actualHorizontalResidueOtherGreenProduct_eq_ite
    (i : actualHorizontalResidueSupportIndex C E σ) :
    letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
    actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i =
      ∏ j : actualHorizontalResidueSupportIndex C E σ,
        (if actualHorizontalResidueSupportPoint C E σ j = actualHorizontalResidueSupportPoint C E σ i
          then 1 else G (actualHorizontalResidueSupportPoint C E σ j)
            (actualHorizontalResidueSupportPoint C E σ i)) := by
  classical
  letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
  unfold actualHorizontalResidueOtherGreenProduct
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, one_mul]
  refine Finset.prod_congr (by congr) (fun j hj => ?_)
  rw [if_neg]
  intro h
  exact (Finset.ne_of_mem_erase (by convert hj)) (actualHorizontalResidueSupportPoint_injective C E σ h)

/-- ∏ over the whole support of the other-support Green factors is V⁻². -/
theorem actualHorizontalResidueOtherGreenProduct_prod_eq_unitFactor :
    letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
    ∏ i : actualHorizontalResidueSupportIndex C E σ,
        actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i =
      (actualRRUnitOrderedGreenFactor C₀ σ hSmooth P A hConnected
        (primeHorizontalOrderedPoints C₀ E σ))⁻¹ ^ 2 := by
  classical
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
  rw [← actualRRResidueOtherGreenProduct_eq_unitFactor C₀ σ hSmooth P A hConnected
    (primeHorizontalOrderedPoints C₀ E σ) ((greenSymNodup%) C₀ E σ)]
  let I := actualHorizontalResidueSupportIndex C E σ
  let eqv := Fintype.equivFin I
  let p := actualHorizontalResidueSupportPoint C E σ
  have hss : primeHorizontalOrderedPoints C₀ E σ = List.ofFn (fun a => p (eqv.symm a)) := rfl
  rw [hss]
  unfold actualRRResidueOtherGreenProduct
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
  simp_rw [actualHorizontalResidueOtherGreenProduct_eq_ite C E σ hSmooth P A hConnected]
  rw [← eqv.symm.prod_comp]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [← eqv.symm.prod_comp]

/-- The same product in any ordering e of the support. -/
theorem actualHorizontalResidueOtherGreenProduct_prod_equiv_eq_unitFactor {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ) :
    ∏ a : Fin n, actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected (e a) =
      (actualRRUnitOrderedGreenFactor C₀ σ hSmooth P A hConnected
        (primeHorizontalOrderedPoints C₀ E σ))⁻¹ ^ 2 := by
  letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
  rw [e.prod_comp]
  exact actualHorizontalResidueOtherGreenProduct_prod_eq_unitFactor C E σ hSmooth P A hConnected

end ArithCoh.Faltings.RiemannRochConstruction
