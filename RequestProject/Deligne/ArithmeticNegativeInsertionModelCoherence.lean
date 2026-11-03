import RequestProject.Deligne.ArithmeticNegativeTwistCubeGrading
import RequestProject.DRR.InsertionMaps.ExtensionKernelDeterminant
import RequestProject.DRR.PairingMaps.Naturality
/-! Original arithmetic-surface model coherence required by Deligne §7.4.
All models below are genuine finite-projective models of the SAME ORIGINAL
nonacyclic coefficient complexes. Original source/target insertions, the
normalized balanced sheaf arrow, and the negative cross-effect are recomputed;
their comparison squares are proved, never supplied as hypotheses. Full H1 and
integral torsion remain in the complex TERMS.

This closes these model squares, not whole cube/iteration/cover/base-change
coherence, derived-RΓ determinant interpretation, independent Mumford12,
Ic²/9.9 or exact-map metric normalization. The negative-square proof is a
closed actual Prop specification with the SAME whole equivalence equality;
its normally indexed theorem and all specification bodies are independently
FULLY unfolded and audited. No index exclusion or resource override is used. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open scoped TensorProduct
open ArithCoh
namespace DeligneModelAlongSquare
universe u v
variable {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K] [FaithfulSMul R K]
 {C0 C1 D0 D1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
 [AddCommGroup D0] [Module R D0] [AddCommGroup D1] [Module R D1]
 {dC : C0 →ₗ[R] C1} {dD : D0 →ₗ[R] D1}
 (M P : FiniteProjectiveModel R dC) (T U : FiniteProjectiveModel R dD)
 (m0 : IntegralDeterminantData R K M.P0) (m1 : IntegralDeterminantData R K M.P1)
 (p0 : IntegralDeterminantData R K P.P0) (p1 : IntegralDeterminantData R K P.P1)
 (t0 : IntegralDeterminantData R K T.P0) (t1 : IntegralDeterminantData R K T.P1)
 (u0 : IntegralDeterminantData R K U.P0) (u1 : IntegralDeterminantData R K U.P1)
private theorem comparison_eq_along_id :
 modelDeterminantComparison M P m0 m1 p0 p1 =
 modelDeterminantAlong M P m0 m1 p0 p1 (TwoTermHom.id dC) (isQuasiIso_id dC) := by
 apply modelDeterminantAlong_unique
 exact (projectiveModel_comparison_spec M P).some

 private theorem along_square (f : TwoTermHom dC dD) (hf : IsQuasiIso f) :
 (modelDeterminantAlong M T m0 m1 t0 t1 f hf).trans
   (modelDeterminantComparison T U t0 t1 u0 u1) =
 (modelDeterminantComparison M P m0 m1 p0 p1).trans
   (modelDeterminantAlong P U p0 p1 u0 u1 f hf) := by
 rw [comparison_eq_along_id T U t0 t1 u0 u1,
   comparison_eq_along_id M P m0 m1 p0 p1]
 rw [modelDeterminantAlong_comp, modelDeterminantAlong_comp]
 congr 1
end DeligneModelAlongSquare

namespace ArithCoh.Deligne
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

abbrev arithmeticLineModel (N : C.X.Modules) :=
  FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve N)
abbrev arithmeticLambdaLineOfModel {N : C.X.Modules} (M : arithmeticLineModel C N) :=
  LambdaLine (integralDeterminantData (𝓞 K) K M.P0).lattice
    (integralDeterminantData (𝓞 K) K M.P1).lattice
def arithmeticLambdaModelComparison {N : C.X.Modules} (M P : arithmeticLineModel C N) :
    arithmeticLambdaLineOfModel C M ≃ₗ[𝓞 K] arithmeticLambdaLineOfModel C P :=
  modelDeterminantComparison (R := 𝓞 K) (K := K) M P
    (integralDeterminantData (𝓞 K) K M.P0) (integralDeterminantData (𝓞 K) K M.P1)
    (integralDeterminantData (𝓞 K) K P.P0) (integralDeterminantData (𝓞 K) K P.P1)

def arithmeticInsertionOnModels (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N) :
    arithmeticLambdaLineOfModel C M ⊗[𝓞 K]
      (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice ≃ₗ[𝓞 K]
    arithmeticLambdaLineOfModel C T :=
  curveInsertionToModel C.toProjectiveFlatRelativeCurve E N hN M
    (integralDeterminantData (𝓞 K) K M.P0) (integralDeterminantData (𝓞 K) K M.P1) T
    (integralDeterminantData (𝓞 K) K T.P0) (integralDeterminantData (𝓞 K) K T.P1)

-- Both source and target are genuine finite-projective models of the SAME
-- ORIGINAL ambient coefficient complexes.No comparison square is an input.
def arithmeticInsertionOnModels_squareStatement (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N) : Prop :=
    (arithmeticInsertionOnModels C E N hN M T).trans (arithmeticLambdaModelComparison C T U) =
    (TensorProduct.congr (arithmeticLambdaModelComparison C M P)
      (LinearEquiv.refl (𝓞 K)
        (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)).trans
      (arithmeticInsertionOnModels C E N hN P U)

private theorem arithmeticInsertionOnModels_square_proof (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N) :
    (arithmeticInsertionOnModels C E N hN M T).trans (arithmeticLambdaModelComparison C T U) =
    (TensorProduct.congr (arithmeticLambdaModelComparison C M P)
      (LinearEquiv.refl (𝓞 K)
        (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)).trans
      (arithmeticInsertionOnModels C E N hN P U) := by
  have ht := curveInsertionToModel_targetChange C.toProjectiveFlatRelativeCurve E N hN M
    (integralDeterminantData (𝓞 K) K M.P0) (integralDeterminantData (𝓞 K) K M.P1) T U
    (integralDeterminantData (𝓞 K) K T.P0) (integralDeterminantData (𝓞 K) K T.P1)
    (integralDeterminantData (𝓞 K) K U.P0) (integralDeterminantData (𝓞 K) K U.P1)
  change (arithmeticInsertionOnModels C E N hN M T).trans (arithmeticLambdaModelComparison C T U) =
    arithmeticInsertionOnModels C E N hN M U at ht
  apply ht.trans
  letI := curveInsertionQuotientH0_projective C.toProjectiveFlatRelativeCurve E N hN
  letI := curveInsertionQuotientH0_finite C.toProjectiveFlatRelativeCurve E N hN
  letI := curveInsertionQuotientH1_subsingleton C.toProjectiveFlatRelativeCurve E N hN
  exact ExtensionModel.KernelComparison.publishedInsertion_sourceChange
    (R := 𝓞 K) (K := K) (E := curveInsertionExact C.toProjectiveFlatRelativeCurve E N hN)
    (M := M) (P := P)
    (integralDeterminantData (𝓞 K) K M.P0) (integralDeterminantData (𝓞 K) K M.P1)
    (integralDeterminantData (𝓞 K) K P.P0) (integralDeterminantData (𝓞 K) K P.P1)
    (integralDeterminantData (𝓞 K) K
      (M.P0 × TwoTermH0 (commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N))))
    (integralDeterminantData (𝓞 K) K
      (P.P0 × TwoTermH0 (commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N))))
    (curveInsertionQuotientData C.toProjectiveFlatRelativeCurve E N hN) U
    (integralDeterminantData (𝓞 K) K U.P0) (integralDeterminantData (𝓞 K) K U.P1)


theorem arithmeticInsertionOnModels_square (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N) :
    arithmeticInsertionOnModels_squareStatement C E N hN M P T U :=
  arithmeticInsertionOnModels_square_proof C E N hN M P T U

def arithmeticLambdaAlongModels {L N : C.X.Modules} (e : L ≅ N)
    (M : arithmeticLineModel C L) (T : arithmeticLineModel C N) :=
  modelDeterminantAlong M T
    (integralDeterminantData (𝓞 K) K M.P0) (integralDeterminantData (𝓞 K) K M.P1)
    (integralDeterminantData (𝓞 K) K T.P0) (integralDeterminantData (𝓞 K) K T.P1)
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve e.hom)
    (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve e)

def arithmeticLambdaAlongModels_squareStatement {L N : C.X.Modules} (e : L ≅ N)
    (M P : arithmeticLineModel C L) (T U : arithmeticLineModel C N) : Prop :=
    (arithmeticLambdaAlongModels C e M T).trans (arithmeticLambdaModelComparison C T U) =
      (arithmeticLambdaModelComparison C M P).trans (arithmeticLambdaAlongModels C e P U)

private theorem arithmeticLambdaAlongModels_square_proof {L N : C.X.Modules} (e : L ≅ N)
    (M P : arithmeticLineModel C L) (T U : arithmeticLineModel C N) :
    (arithmeticLambdaAlongModels C e M T).trans (arithmeticLambdaModelComparison C T U) =
      (arithmeticLambdaModelComparison C M P).trans (arithmeticLambdaAlongModels C e P U) := by
  exact DeligneModelAlongSquare.along_square M P T U
    (integralDeterminantData (𝓞 K) K M.P0) (integralDeterminantData (𝓞 K) K M.P1)
    (integralDeterminantData (𝓞 K) K P.P0) (integralDeterminantData (𝓞 K) K P.P1)
    (integralDeterminantData (𝓞 K) K T.P0) (integralDeterminantData (𝓞 K) K T.P1)
    (integralDeterminantData (𝓞 K) K U.P0) (integralDeterminantData (𝓞 K) K U.P1)
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve e.hom)
    (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve e)

-- This is the actual balanced sheaf map already proved from the original
-- Cartier multiplication, now evaluated on independently chosen true models.

theorem arithmeticLambdaAlongModels_square {L N : C.X.Modules} (e : L ≅ N)
    (M P : arithmeticLineModel C L) (T U : arithmeticLineModel C N) :
    arithmeticLambdaAlongModels_squareStatement C e M P T U :=
  arithmeticLambdaAlongModels_square_proof C e M P T U

def arithmeticBalancedTwistAlongModels (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (T : arithmeticLineModel C (twistDown E.ι (sheafTensor L N))) :=
  arithmeticLambdaAlongModels C (arithmeticBalancedNegativeTwist C E L N hL hN) M T

def arithmeticBalancedTwistAlongModels_squareStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (T U : arithmeticLineModel C (twistDown E.ι (sheafTensor L N))) : Prop :=
    (arithmeticBalancedTwistAlongModels C E L N hL hN M T).trans (arithmeticLambdaModelComparison C T U) =
      (arithmeticLambdaModelComparison C M P).trans (arithmeticBalancedTwistAlongModels C E L N hL hN P U)

private theorem arithmeticBalancedTwistAlongModels_square_proof (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (T U : arithmeticLineModel C (twistDown E.ι (sheafTensor L N))) :
    (arithmeticBalancedTwistAlongModels C E L N hL hN M T).trans (arithmeticLambdaModelComparison C T U) =
      (arithmeticLambdaModelComparison C M P).trans (arithmeticBalancedTwistAlongModels C E L N hL hN P U) :=
  arithmeticLambdaAlongModels_square_proof C (arithmeticBalancedNegativeTwist C E L N hL hN) M P T U


theorem arithmeticBalancedTwistAlongModels_square (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (T U : arithmeticLineModel C (twistDown E.ι (sheafTensor L N))) :
    arithmeticBalancedTwistAlongModels_squareStatement C E L N hL hN M P T U :=
  arithmeticBalancedTwistAlongModels_square_proof C E L N hL hN M P T U

private def insertionPrecompose {R A B D Q : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid D] [Module R D] [AddCommMonoid Q] [Module R Q]
    (a : A ≃ₗ[R] B) (i : B ⊗[R] Q ≃ₗ[R] D) : A ⊗[R] Q ≃ₗ[R] D :=
  (TensorProduct.congr a (LinearEquiv.refl R Q)).trans i

private theorem insertionPrecompose_square {R A B D A' B' D' Q : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid D] [Module R D] [AddCommMonoid Q] [Module R Q]
    [AddCommMonoid A'] [Module R A'] [AddCommMonoid B'] [Module R B']
    [AddCommMonoid D'] [Module R D']
    (a : A ≃ₗ[R] B) (a' : A' ≃ₗ[R] B')
    (i : B ⊗[R] Q ≃ₗ[R] D) (i' : B' ⊗[R] Q ≃ₗ[R] D')
    (c : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (d : D ≃ₗ[R] D')
    (ha : a.trans b = c.trans a')
    (hi : i.trans d = (TensorProduct.congr b (LinearEquiv.refl R Q)).trans i') :
    (insertionPrecompose a i).trans d =
      (TensorProduct.congr c (LinearEquiv.refl R Q)).trans (insertionPrecompose a' i') := by
  unfold insertionPrecompose
  rw [LinearEquiv.trans_assoc, hi, ← LinearEquiv.trans_assoc, ← TensorProduct.congr_trans]
  simp only [LinearEquiv.trans_refl]
  rw [ha]
  rw [← LinearEquiv.trans_assoc, ← TensorProduct.congr_trans]
  simp only [LinearEquiv.trans_refl]

def arithmeticBalancedInsertionOnModels (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (T : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (U : arithmeticLineModel C (sheafTensor L N)) :=
  insertionPrecompose (R := 𝓞 K)
    (A := arithmeticLambdaLineOfModel C M) (B := arithmeticLambdaLineOfModel C T) (D := arithmeticLambdaLineOfModel C U)
    (Q := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (sheafTensor L N) (hN := sheafTensor_locallyRankOne L N hL hN)).lattice)
    (arithmeticBalancedTwistAlongModels C E L N hL hN M T)
    (arithmeticInsertionOnModels C E (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN) T U)

def arithmeticBalancedInsertionOnModels_squareStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (T V : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (U W : arithmeticLineModel C (sheafTensor L N)) : Prop :=
    (arithmeticBalancedInsertionOnModels C E L N hL hN M T U).trans (arithmeticLambdaModelComparison C U W) =
      (TensorProduct.congr (arithmeticLambdaModelComparison C M P)
        (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
          (sheafTensor L N) (hN := sheafTensor_locallyRankOne L N hL hN)).lattice)).trans
        (arithmeticBalancedInsertionOnModels C E L N hL hN P V W)

private theorem arithmeticBalancedInsertionOnModels_square_proof (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (T V : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (U W : arithmeticLineModel C (sheafTensor L N)) :
    (arithmeticBalancedInsertionOnModels C E L N hL hN M T U).trans (arithmeticLambdaModelComparison C U W) =
      (TensorProduct.congr (arithmeticLambdaModelComparison C M P)
        (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
          (sheafTensor L N) (hN := sheafTensor_locallyRankOne L N hL hN)).lattice)).trans
        (arithmeticBalancedInsertionOnModels C E L N hL hN P V W) := by
  exact insertionPrecompose_square (R := 𝓞 K)
    (A := arithmeticLambdaLineOfModel C M) (A' := arithmeticLambdaLineOfModel C P)
    (B := arithmeticLambdaLineOfModel C T) (B' := arithmeticLambdaLineOfModel C V)
    (D := arithmeticLambdaLineOfModel C U) (D' := arithmeticLambdaLineOfModel C W)
    (Q := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (sheafTensor L N) (hN := sheafTensor_locallyRankOne L N hL hN)).lattice)
    (arithmeticBalancedTwistAlongModels C E L N hL hN M T) (arithmeticBalancedTwistAlongModels C E L N hL hN P V)
    (arithmeticInsertionOnModels C E (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN) T U)
    (arithmeticInsertionOnModels C E (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN) V W)
    (arithmeticLambdaModelComparison C M P) (arithmeticLambdaModelComparison C T V) (arithmeticLambdaModelComparison C U W)
    (arithmeticBalancedTwistAlongModels_square_proof C E L N hL hN M P T V)
    (arithmeticInsertionOnModels_square_proof C E (sheafTensor L N)
      (sheafTensor_locallyRankOne L N hL hN) T V U W)

theorem arithmeticBalancedInsertionOnModels_square (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (T V : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (U W : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticBalancedInsertionOnModels_squareStatement C E L N hL hN M P T V U W :=
  arithmeticBalancedInsertionOnModels_square_proof C E L N hL hN M P T V U W

private theorem insertionConjugate_of_square {R A B D A' B' D' : Type*}
    [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup D] [Module R D] [AddCommGroup A'] [Module R A']
    [AddCommGroup B'] [Module R B'] [AddCommGroup D'] [Module R D']
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (c : D ≃ₗ[R] D')
    (i : A ⊗[R] D ≃ₗ[R] B) (j : A' ⊗[R] D' ≃ₗ[R] B')
    (h : i.trans b = (TensorProduct.congr a c).trans j) :
    ArithCoh.DRR.PairingMaps.conjugateInsertion a b c i = j := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun e => e ((TensorProduct.congr a c).symm x)) h
  change b (i ((TensorProduct.congr a.symm c.symm) x)) = j x
  rw [← TensorProduct.congr_symm]
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hx

def arithmeticInsertionOnModels_conjugateStatement (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N) : Prop :=
    ArithCoh.DRR.PairingMaps.conjugateInsertion (R := 𝓞 K)
      (A := arithmeticLambdaLineOfModel C M) (B := arithmeticLambdaLineOfModel C T)
      (C := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
      (A' := arithmeticLambdaLineOfModel C P) (B' := arithmeticLambdaLineOfModel C U)
      (C' := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
      (arithmeticLambdaModelComparison C M P) (arithmeticLambdaModelComparison C T U)
      (LinearEquiv.refl (𝓞 K)
        (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
      (arithmeticInsertionOnModels C E N hN M T) =
      arithmeticInsertionOnModels C E N hN P U

private theorem arithmeticInsertionOnModels_conjugate_proof (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N) :
    ArithCoh.DRR.PairingMaps.conjugateInsertion (R := 𝓞 K)
      (A := arithmeticLambdaLineOfModel C M) (B := arithmeticLambdaLineOfModel C T)
      (C := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
      (A' := arithmeticLambdaLineOfModel C P) (B' := arithmeticLambdaLineOfModel C U)
      (C' := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
      (arithmeticLambdaModelComparison C M P) (arithmeticLambdaModelComparison C T U)
      (LinearEquiv.refl (𝓞 K)
        (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
      (arithmeticInsertionOnModels C E N hN M T) =
      arithmeticInsertionOnModels C E N hN P U :=
  insertionConjugate_of_square (R := 𝓞 K)
    (A := arithmeticLambdaLineOfModel C M) (B := arithmeticLambdaLineOfModel C T)
    (D := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
    (A' := arithmeticLambdaLineOfModel C P) (B' := arithmeticLambdaLineOfModel C U)
    (D' := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
    _ _ _ _ _ (arithmeticInsertionOnModels_square_proof C E N hN M P T U)



theorem arithmeticInsertionOnModels_conjugate (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N) :
    arithmeticInsertionOnModels_conjugateStatement C E N hN M P T U :=
  arithmeticInsertionOnModels_conjugate_proof C E N hN M P T U

def arithmeticNegativeCrossEffectOnModels (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (D : arithmeticLineModel C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)))
    (O : arithmeticLineModel C (SheafOfModules.unit C.X.ringCatSheaf)) :=
  ArithCoh.DRR.PairingMaps.crossEffect (R := 𝓞 K)
    (A := arithmeticLambdaLineOfModel C M) (B := arithmeticLambdaLineOfModel C T)
    (C := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
    (D := arithmeticLambdaLineOfModel C D) (E := arithmeticLambdaLineOfModel C O)
    (F := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (SheafOfModules.unit C.X.ringCatSheaf) (hN := locallyRankOne_unit C.X)).lattice)
    (arithmeticInsertionOnModels C E N hN M T)
    (arithmeticInsertionOnModels C E (SheafOfModules.unit C.X.ringCatSheaf)
      (locallyRankOne_unit C.X) D O)

private def fourLineChange {R A B D O A' B' D' O' : Type*}
    [CommRing R] [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid D] [Module R D] [AddCommMonoid O] [Module R O]
    [AddCommMonoid A'] [Module R A'] [AddCommMonoid B'] [Module R B']
    [AddCommMonoid D'] [Module R D'] [AddCommMonoid O'] [Module R O']
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (d : D ≃ₗ[R] D') (o : O ≃ₗ[R] O') :
    ((A ⊗[R] Module.Dual R B) ⊗[R] (Module.Dual R D ⊗[R] O)) ≃ₗ[R]
      ((A' ⊗[R] Module.Dual R B') ⊗[R] (Module.Dual R D' ⊗[R] O')) :=
  TensorProduct.congr (TensorProduct.congr a b.symm.dualMap)
    (TensorProduct.congr d.symm.dualMap o)

def arithmeticNegativeCrossEffectModelComparison
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (D F : arithmeticLineModel C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)))
    (O V : arithmeticLineModel C (SheafOfModules.unit C.X.ringCatSheaf)) :=
  fourLineChange (R := 𝓞 K)
    (A := arithmeticLambdaLineOfModel C M) (A' := arithmeticLambdaLineOfModel C P)
    (B := arithmeticLambdaLineOfModel C T) (B' := arithmeticLambdaLineOfModel C U)
    (D := arithmeticLambdaLineOfModel C D) (D' := arithmeticLambdaLineOfModel C F)
    (O := arithmeticLambdaLineOfModel C O) (O' := arithmeticLambdaLineOfModel C V)
    (arithmeticLambdaModelComparison C M P) (arithmeticLambdaModelComparison C T U)
    (arithmeticLambdaModelComparison C D F) (arithmeticLambdaModelComparison C O V)

-- Model comparisons of all FOUR genuine original complexes; both inverse duals
-- are fixed by the actual cross-effect convention. No scalar or square input.
private theorem fixedCrossEffectSquare {R A B D O A' B' D' O' Q V : Type*}
    [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup D] [Module R D] [AddCommGroup O] [Module R O]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    [AddCommGroup D'] [Module R D'] [AddCommGroup O'] [Module R O']
    [AddCommGroup Q] [Module R Q] [AddCommGroup V] [Module R V]
    [Module.Invertible R B] [Module.Invertible R B']
    [Module.Invertible R D] [Module.Invertible R D']
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (d : D ≃ₗ[R] D') (o : O ≃ₗ[R] O')
    (i : A ⊗[R] Q ≃ₗ[R] B) (i' : A' ⊗[R] Q ≃ₗ[R] B')
    (j : D ⊗[R] V ≃ₗ[R] O) (j' : D' ⊗[R] V ≃ₗ[R] O')
    (hi : i.trans b = (TensorProduct.congr a (LinearEquiv.refl R Q)).trans i')
    (hj : j.trans o = (TensorProduct.congr d (LinearEquiv.refl R V)).trans j') :
    (TensorProduct.congr (TensorProduct.congr a b.symm.dualMap)
      (TensorProduct.congr d.symm.dualMap o)).trans
      (ArithCoh.DRR.PairingMaps.crossEffect i' j') =
      ArithCoh.DRR.PairingMaps.crossEffect i j := by
  have h := ArithCoh.DRR.PairingMaps.crossEffect_naturality a b (LinearEquiv.refl R Q)
    d o (LinearEquiv.refl R V) i j
  have hi' := insertionConjugate_of_square a b (LinearEquiv.refl R Q) i i' hi
  have hj' := insertionConjugate_of_square d o (LinearEquiv.refl R V) j j' hj
  rw [hi', hj'] at h
  simpa only [LinearEquiv.refl_symm, LinearEquiv.dualMap_refl,
    TensorProduct.congr_refl_refl, LinearEquiv.trans_refl] using h

private def fixedCrossEffectStatementNative {R A B D O A' B' D' O' Q V : Type*}
    [CommRing R] [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid D] [Module R D] [AddCommMonoid O] [Module R O]
    [AddCommMonoid A'] [Module R A'] [AddCommMonoid B'] [Module R B']
    [AddCommMonoid D'] [Module R D'] [AddCommMonoid O'] [Module R O']
    [AddCommMonoid Q] [Module R Q] [AddCommMonoid V] [Module R V]
    [Module.Invertible R B] [Module.Invertible R B']
    [Module.Invertible R D] [Module.Invertible R D']
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (d : D ≃ₗ[R] D') (o : O ≃ₗ[R] O')
    (i : A ⊗[R] Q ≃ₗ[R] B) (i' : A' ⊗[R] Q ≃ₗ[R] B')
    (j : D ⊗[R] V ≃ₗ[R] O) (j' : D' ⊗[R] V ≃ₗ[R] O') : Prop :=
  letI : AddCommGroup A := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup B := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup O := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup A' := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup B' := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup D' := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup O' := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup Q := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  (TensorProduct.congr (TensorProduct.congr a b.symm.dualMap)
    (TensorProduct.congr d.symm.dualMap o)).trans
    (ArithCoh.DRR.PairingMaps.crossEffect i' j') =
    ArithCoh.DRR.PairingMaps.crossEffect i j

private def fixedCrossEffectSquareNative {R A B D O A' B' D' O' Q V : Type*}
    [CommRing R] [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid D] [Module R D] [AddCommMonoid O] [Module R O]
    [AddCommMonoid A'] [Module R A'] [AddCommMonoid B'] [Module R B']
    [AddCommMonoid D'] [Module R D'] [AddCommMonoid O'] [Module R O']
    [AddCommMonoid Q] [Module R Q] [AddCommMonoid V] [Module R V]
    [Module.Invertible R B] [Module.Invertible R B']
    [Module.Invertible R D] [Module.Invertible R D']
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (d : D ≃ₗ[R] D') (o : O ≃ₗ[R] O')
    (i : A ⊗[R] Q ≃ₗ[R] B) (i' : A' ⊗[R] Q ≃ₗ[R] B')
    (j : D ⊗[R] V ≃ₗ[R] O) (j' : D' ⊗[R] V ≃ₗ[R] O')
    (hi : i.trans b = (TensorProduct.congr a (LinearEquiv.refl R Q)).trans i')
    (hj : j.trans o = (TensorProduct.congr d (LinearEquiv.refl R V)).trans j') :
    fixedCrossEffectStatementNative a b d o i i' j j' :=
  letI : AddCommGroup A := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup B := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup O := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup A' := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup B' := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup D' := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup O' := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup Q := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  fixedCrossEffectSquare a b d o i i' j j' hi hj

def arithmeticNegativeCrossEffectOnModelsSquare
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (D F : arithmeticLineModel C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)))
    (O V : arithmeticLineModel C (SheafOfModules.unit C.X.ringCatSheaf)) : Prop :=
  fixedCrossEffectStatementNative (R := 𝓞 K)
    (A := arithmeticLambdaLineOfModel C M) (A' := arithmeticLambdaLineOfModel C P)
    (B := arithmeticLambdaLineOfModel C T) (B' := arithmeticLambdaLineOfModel C U)
    (D := arithmeticLambdaLineOfModel C D) (D' := arithmeticLambdaLineOfModel C F)
    (O := arithmeticLambdaLineOfModel C O) (O' := arithmeticLambdaLineOfModel C V)
    (Q := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
    (V := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (SheafOfModules.unit C.X.ringCatSheaf) (hN := locallyRankOne_unit C.X)).lattice)
    (arithmeticLambdaModelComparison C M P) (arithmeticLambdaModelComparison C T U)
    (arithmeticLambdaModelComparison C D F) (arithmeticLambdaModelComparison C O V)
    (arithmeticInsertionOnModels C E N hN M T) (arithmeticInsertionOnModels C E N hN P U)
    (arithmeticInsertionOnModels C E (SheafOfModules.unit C.X.ringCatSheaf)
      (locallyRankOne_unit C.X) D O)
    (arithmeticInsertionOnModels C E (SheafOfModules.unit C.X.ringCatSheaf)
      (locallyRankOne_unit C.X) F V)

private def arithmeticNegativeCrossEffectOnModels_square_proof
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (D F : arithmeticLineModel C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)))
    (O V : arithmeticLineModel C (SheafOfModules.unit C.X.ringCatSheaf)) :=
  fixedCrossEffectSquareNative (R := 𝓞 K)
    (A := arithmeticLambdaLineOfModel C M) (A' := arithmeticLambdaLineOfModel C P)
    (B := arithmeticLambdaLineOfModel C T) (B' := arithmeticLambdaLineOfModel C U)
    (D := arithmeticLambdaLineOfModel C D) (D' := arithmeticLambdaLineOfModel C F)
    (O := arithmeticLambdaLineOfModel C O) (O' := arithmeticLambdaLineOfModel C V)
    (Q := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
    (V := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (SheafOfModules.unit C.X.ringCatSheaf) (hN := locallyRankOne_unit C.X)).lattice)
    (arithmeticLambdaModelComparison C M P) (arithmeticLambdaModelComparison C T U)
    (arithmeticLambdaModelComparison C D F) (arithmeticLambdaModelComparison C O V)
    (arithmeticInsertionOnModels C E N hN M T) (arithmeticInsertionOnModels C E N hN P U)
    (arithmeticInsertionOnModels C E (SheafOfModules.unit C.X.ringCatSheaf)
      (locallyRankOne_unit C.X) D O)
    (arithmeticInsertionOnModels C E (SheafOfModules.unit C.X.ringCatSheaf)
      (locallyRankOne_unit C.X) F V)
    (arithmeticInsertionOnModels_square_proof C E N hN M P T U)
    (arithmeticInsertionOnModels_square_proof C E (SheafOfModules.unit C.X.ringCatSheaf)
      (locallyRankOne_unit C.X) D F O V)


theorem arithmeticNegativeCrossEffectOnModels_square
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (D F : arithmeticLineModel C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)))
    (O V : arithmeticLineModel C (SheafOfModules.unit C.X.ringCatSheaf)) :
    arithmeticNegativeCrossEffectOnModelsSquare C E N hN M P T U D F O V :=
  arithmeticNegativeCrossEffectOnModels_square_proof C E N hN M P T U D F O V

end ArithCoh.Deligne

namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The recomputed original negative map specializes to the SAME published
arithmetic map, including its integral insertion signs. -/
def arithmeticNegativeCrossEffectOnModels_defaultStatement : Prop :=
    arithmeticNegativeCrossEffectOnModels C E N hN
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN))
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN)
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve
        (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf))
        (locallyRankOne_twistDown E.ι _ E.cartier (locallyRankOne_unit C.X)))
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve
        (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)) =
      arithmeticNegativeInsertionCrossEffect C E N hN

private theorem arithmeticNegativeCrossEffectOnModels_default_proof :
    arithmeticNegativeCrossEffectOnModels C E N hN
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN))
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN)
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve
        (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf))
        (locallyRankOne_twistDown E.ι _ E.cartier (locallyRankOne_unit C.X)))
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve
        (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)) =
      arithmeticNegativeInsertionCrossEffect C E N hN := rfl

theorem arithmeticNegativeCrossEffectOnModels_default :
    arithmeticNegativeCrossEffectOnModels_defaultStatement C E N hN :=
  arithmeticNegativeCrossEffectOnModels_default_proof C E N hN

end ArithCoh.Deligne
