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

section TwoTermHomotopyApply
variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 S0 S1 T0 T1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [AddCommGroup Q0]
  [AddCommGroup Q1] [AddCommGroup S0] [AddCommGroup S1] [AddCommGroup T0] [AddCommGroup T1]
  [Module R P0] [Module R P1] [Module R Q0] [Module R Q1] [Module R S0] [Module R S1]
  [Module R T0] [Module R T1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1} {dT : T0 →ₗ[R] T1}

theorem twoTermHomotopy_H0map_apply {g : TwoTermHom dQ dS} {a : TwoTermHom dP dQ}
    {v : TwoTermHom dT dS} {u : TwoTermHom dP dT} (H : TwoTermHomotopy (g.comp a) (v.comp u))
    (x : TwoTermH0 dP) : g.H0map (a.H0map x) = v.H0map (u.H0map x) := by
  have h := LinearMap.congr_fun (H0map_eq_of_homotopy H) x
  rwa [TwoTermHom.H0map_comp, TwoTermHom.H0map_comp] at h

theorem twoTermHomotopy_H1map_apply {g : TwoTermHom dQ dS} {a : TwoTermHom dP dQ}
    {v : TwoTermHom dT dS} {u : TwoTermHom dP dT} (H : TwoTermHomotopy (g.comp a) (v.comp u))
    (x : TwoTermH1 dP) : g.H1map (a.H1map x) = v.H1map (u.H1map x) := by
  have h := LinearMap.congr_fun (H1map_eq_of_homotopy H) x
  rwa [TwoTermHom.H1map_comp, TwoTermHom.H1map_comp] at h

theorem actualTorsionFreeEquiv_square {M' N' P' Q' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] [AddCommGroup P'] [Module R P'] [AddCommGroup Q']
    [Module R Q'] (a : M' →ₗ[R] N') (b : P' →ₗ[R] Q') (eA : M' ≃ₗ[R] P') (eB : N' ≃ₗ[R] Q')
    (h : ∀ x, eB (a x) = b (eA x)) (y : M' ⧸ Submodule.torsion R M') :
    actualTorsionFreeEquiv eB (actualTorsionFreeMap a y) =
      actualTorsionFreeMap b (actualTorsionFreeEquiv eA y) := by
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    change (Submodule.torsion R Q').mkQ (eB (a x)) = (Submodule.torsion R Q').mkQ (b (eA x))
    rw [h]

end TwoTermHomotopyApply

section ActualAugmentation
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) {L L' : C.X.Modules}
  (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L'))

theorem actualCanonicalModelH0_apply {L : C.X.Modules}
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) (x : TwoTermH0 M.d) :
    actualCanonicalModelH0 C M x = commonCechTruncationH0 C L (M.toC.H0map x) := rfl

theorem actualCanonicalModelH1_apply {L : C.X.Modules} (hL : LocallyRankOne L)
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) (x : TwoTermH1 M.d) :
    actualCanonicalModelH1 C hL M x = commonCechTruncationH1 C L hL (M.toC.H1map x) := rfl

theorem actualCanonicalModelH0_naturality (x : TwoTermH0 M.d) :
    actualCanonicalModelH0 C N ((commonCechSourceModelMap C f M N).H0map x) =
      cohomologyLinearMap (baseHom C.f) f 0 (actualCanonicalModelH0 C M x) := by
  have hx : N.toC.H0map ((commonCechSourceModelMap C f M N).H0map x) =
      (commonCechTruncationMap C f).H0map (M.toC.H0map x) :=
    twoTermHomotopy_H0map_apply
      (modelComparisonAlong_homotopy M N (commonCechTruncationMap C f)) x
  exact (actualCanonicalModelH0_apply C N _).trans ((congrArg (commonCechTruncationH0 C L') hx).trans
    ((commonCechTruncationH0_naturality C f (M.toC.H0map x)).trans
      (congrArg (cohomologyLinearMap (baseHom C.f) f 0) (actualCanonicalModelH0_apply C M x).symm)))

theorem actualCanonicalModelH1_naturality (x : TwoTermH1 M.d) :
    actualCanonicalModelH1 C hL' N ((commonCechSourceModelMap C f M N).H1map x) =
      cohomologyLinearMap (baseHom C.f) f 1 (actualCanonicalModelH1 C hL M x) := by
  have hx : N.toC.H1map ((commonCechSourceModelMap C f M N).H1map x) =
      (commonCechTruncationMap C f).H1map (M.toC.H1map x) :=
    twoTermHomotopy_H1map_apply
      (modelComparisonAlong_homotopy M N (commonCechTruncationMap C f)) x
  exact (actualCanonicalModelH1_apply C hL' N _).trans
    ((congrArg (commonCechTruncationH1 C L' hL') hx).trans
    ((commonCechTruncationH1_naturality C f hL hL' (M.toC.H1map x)).trans
      (congrArg (cohomologyLinearMap (baseHom C.f) f 1)
        (actualCanonicalModelH1_apply C hL M x).symm)))

def actualCanonicalModelH1Free := actualTorsionFreeEquiv (actualCanonicalModelH1 C hL M)

theorem actualCanonicalModelH1Free_naturality (x : integralH1Free M.d) :
    actualCanonicalModelH1Free C hL' N
        (actualTorsionFreeMap (commonCechSourceModelMap C f M N).H1map x) =
      actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1)
        (actualCanonicalModelH1Free C hL M x) := by
  exact actualTorsionFreeEquiv_square _ _ _ _ (actualCanonicalModelH1_naturality C hL hL' f M N) x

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

theorem actualCanonicalModel_H0map_injective
    (hf0 : Function.Injective (cohomologyLinearMap (baseHom C.f) f 0)) :
    Function.Injective (commonCechSourceModelMap C f M N).H0map := by
  intro x y h
  apply (actualCanonicalModelH0 C M).injective
  apply hf0
  exact (actualCanonicalModelH0_naturality C f M N x).symm.trans
    ((congrArg (actualCanonicalModelH0 C N) h).trans
      (actualCanonicalModelH0_naturality C f M N y))

include hL hL' in
theorem actualCanonicalModel_H1Free_injective
    (hf1 : Function.Injective (actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1))) :
    Function.Injective (actualTorsionFreeMap (commonCechSourceModelMap C f M N).H1map) := by
  intro x y h
  apply (actualCanonicalModelH1Free C hL M).injective
  apply hf1
  exact (actualCanonicalModelH1Free_naturality C hL hL' f M N x).symm.trans
    ((congrArg (actualCanonicalModelH1Free C hL' N) h).trans
      (actualCanonicalModelH1Free_naturality C hL hL' f M N y))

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
  have hF0 := actualCanonicalModel_H0map_injective C0 f M M' hf0
  have hF1 := actualCanonicalModel_H1Free_injective C0 hL hL' f M M' hf1
  constructor
  · exact (Nat.card_congr eG0.toEquiv).symm.trans
      ((actualTraceH0_index_eq_H1Free F G a b ha hb H hF1).trans
        (Nat.card_congr eF1.toEquiv))
  · exact (Nat.card_congr eG1.toEquiv).symm.trans
      ((actualTraceH1Free_index_eq_H0 F G a b ha hb H hF0).trans
        (Nat.card_congr eF0.toEquiv))

end ArithmeticIndexSwap
end ArithCoh.Faltings.RiemannRochConstruction
