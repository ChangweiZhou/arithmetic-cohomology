import FaltingsRRVerticalModelDualIndices
import FaltingsRROriginalCommonCechH1Naturality
import RequestProject.SerreLambda.CommonCechSourceModelHomotopy
import FaltingsRRActualCanonicalModelCore

/- SOURCE ONLY / UNCOMPILED. Exact model augmentations transport the actual
trace-square cokernel comparisons to arithmetic sheaf cohomology. H1 uses the
existing uncompiled CommonCech H1 naturality application unchanged. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.Faltings.ActualRR ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.RiemannRochConstruction

section ActualAugmentation
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) {L L' : C.X.Modules}
  (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L'))

theorem actualCanonicalModelH0_naturality (x : TwoTermH0 M.d) :
    actualCanonicalModelH0 C N ((commonCechSourceModelMap C f M N).H0map x) =
      cohomologyLinearMap (baseHom C.f) f 0 (actualCanonicalModelH0 C M x) := by
  have h := H0map_eq_of_homotopy
    (modelComparisonAlong_homotopy M N (commonCechTruncationMap C f))
  have hx := LinearMap.congr_fun h x
  change N.toC.H0map ((commonCechSourceModelMap C f M N).H0map x) =
    (commonCechTruncationMap C f).H0map (M.toC.H0map x) at hx
  change commonCechTruncationH0 C L'
      (N.toC.H0map ((commonCechSourceModelMap C f M N).H0map x)) = _
  rw [hx]
  exact commonCechTruncationH0_naturality C f (M.toC.H0map x)

theorem actualCanonicalModelH1_naturality (x : TwoTermH1 M.d) :
    actualCanonicalModelH1 C hL' N ((commonCechSourceModelMap C f M N).H1map x) =
      cohomologyLinearMap (baseHom C.f) f 1 (actualCanonicalModelH1 C hL M x) := by
  have h := H1map_eq_of_homotopy
    (modelComparisonAlong_homotopy M N (commonCechTruncationMap C f))
  have hx := LinearMap.congr_fun h x
  change N.toC.H1map ((commonCechSourceModelMap C f M N).H1map x) =
    (commonCechTruncationMap C f).H1map (M.toC.H1map x) at hx
  change commonCechTruncationH1 C L' hL'
      (N.toC.H1map ((commonCechSourceModelMap C f M N).H1map x)) = _
  rw [hx]
  exact commonCechTruncationH1_naturality C f hL hL' (M.toC.H1map x)

def actualCanonicalModelH1Free := actualTorsionFreeEquiv (actualCanonicalModelH1 C hL M)

theorem actualCanonicalModelH1Free_naturality (x : integralH1Free M.d) :
    actualCanonicalModelH1Free C hL' N
        (actualTorsionFreeMap (commonCechSourceModelMap C f M N).H1map x) =
      actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1)
        (actualCanonicalModelH1Free C hL M x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L' 1)).mkQ
        (actualCanonicalModelH1 C hL' N ((commonCechSourceModelMap C f M N).H1map x)) = _
    rw [actualCanonicalModelH1_naturality C hL hL' f M N]
    rfl

def actualCanonicalModelH0CokernelEquiv :
    (TwoTermH0 N.d ⧸ LinearMap.range (commonCechSourceModelMap C f M N).H0map) ≃ₗ[𝓞 K]
      HR (baseHom C.f) L' 0 ⧸ LinearMap.range (cohomologyLinearMap (baseHom C.f) f 0) :=
  actualCokernelEquivOfSquare _ _ (actualCanonicalModelH0 C M) (actualCanonicalModelH0 C N)
    (actualCanonicalModelH0_naturality C f M N)

def actualCanonicalModelH1FreeCokernelEquiv :
    (integralH1Free N.d ⧸
      LinearMap.range (actualTorsionFreeMap (commonCechSourceModelMap C f M N).H1map)) ≃ₗ[𝓞 K]
      (HR (baseHom C.f) L' 1 ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) L' 1)) ⧸
        LinearMap.range (actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1)) :=
  actualCokernelEquivOfSquare _ _ (actualCanonicalModelH1Free C hL M)
    (actualCanonicalModelH1Free C hL' N) (actualCanonicalModelH1Free_naturality C hL hL' f M N)

end ActualAugmentation

section ArithmeticIndexSwap
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) {L L' : C.X.Modules}
  (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')

abbrev actualArithmeticH0Cokernel :=
  HR (baseHom C.f) L' 0 ⧸ LinearMap.range (cohomologyLinearMap (baseHom C.f) f 0)
abbrev actualArithmeticH1FreeCokernel :=
  (HR (baseHom C.f) L' 1 ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) L' 1)) ⧸
    LinearMap.range (actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1))

/-- Geometric ambient Serre duality swaps the two ACTUAL arithmetic image
indices, for the original f and its original contravariant target map.
The finite/injective assumptions are discharged for native Cartier f below
from the existing six-term row, not assumed as numerical index equations. -/
theorem actualArithmeticSerre_image_indices
    (hf0 : Function.Injective (cohomologyLinearMap (baseHom C.f) f 0))
    (hf1 : Function.Injective (actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1)))
    [Finite (actualArithmeticH0Cokernel C f)]
    [Finite (actualArithmeticH1FreeCokernel C f)] :
    Nat.card (actualArithmeticH0Cokernel C (arithmeticSerreTargetMap C hL hL' f)) =
        Nat.card (actualArithmeticH1FreeCokernel C f) ∧
    Nat.card (actualArithmeticH1FreeCokernel C (arithmeticSerreTargetMap C hL hL' f)) =
        Nat.card (actualArithmeticH0Cokernel C f) := by
  let C0 := C.toProjectiveFlatRelativeCurve
  let S := arithmeticSerreTarget C L hL
  let S' := arithmeticSerreTarget C L' hL'
  let hS := arithmeticSerreTarget_locallyRankOne C L hL
  let hS' := arithmeticSerreTarget_locallyRankOne C L' hL'
  let M := commonCechFiniteModel C0 L hL
  let M' := commonCechFiniteModel C0 L' hL'
  let N := commonCechFiniteModel C0 S hS
  let N' := commonCechFiniteModel C0 S' hS'
  let F := commonCechSourceModelMap C0 f M M'
  let g := arithmeticSerreTargetMap C hL hL' f
  let G := arithmeticSerreTargetModelMap C L L' hL hL' f N N'
  let a := arithmeticSerreGeometricModelTrace C L hL M N
  let b := arithmeticSerreGeometricModelTrace C L' hL' M' N'
  have ha := arithmeticSerreGeometricModelTrace_isQuasiIso C L hL M N
  have hb := arithmeticSerreGeometricModelTrace_isQuasiIso C L' hL' M' N'
  let H := (arithmeticSerreGeometricModelTrace_naturality C L L' hL hL' f M M' N N').some
  let eF0 := actualCanonicalModelH0CokernelEquiv C0 f M M'
  let eF1 := actualCanonicalModelH1FreeCokernelEquiv C0 hL hL' f M M'
  let eG0 := actualCanonicalModelH0CokernelEquiv C0 g N' N
  let eG1 := actualCanonicalModelH1FreeCokernelEquiv C0 hS' hS g N' N
  letI : Finite (TwoTermH0 M'.d ⧸ LinearMap.range F.H0map) :=
    Finite.of_injective eF0 eF0.injective
  letI : Finite (integralH1Free M'.d ⧸ LinearMap.range (actualTorsionFreeMap F.H1map)) :=
    Finite.of_injective eF1 eF1.injective
  have hF0 : Function.Injective F.H0map := by
    intro x y h
    apply (actualCanonicalModelH0 C0 M).injective
    apply hf0
    rw [← actualCanonicalModelH0_naturality C0 f M M' x,
      ← actualCanonicalModelH0_naturality C0 f M M' y, h]
  have hF1 : Function.Injective (actualTorsionFreeMap F.H1map) := by
    intro x y h
    apply (actualCanonicalModelH1Free C0 hL M).injective
    apply hf1
    rw [← actualCanonicalModelH1Free_naturality C0 hL hL' f M M' x,
      ← actualCanonicalModelH1Free_naturality C0 hL hL' f M M' y, h]
  constructor
  · exact (Nat.card_congr eG0.toEquiv).symm.trans
      ((actualTraceH0_index_eq_H1Free F G a b ha hb H hF1).trans
        (Nat.card_congr eF1.toEquiv))
  · exact (Nat.card_congr eG1.toEquiv).symm.trans
      ((actualTraceH1Free_index_eq_H0 F G a b ha hb H hF0).trans
        (Nat.card_congr eF0.toEquiv))

end ArithmeticIndexSwap
end ArithCoh.Faltings.RiemannRochConstruction
