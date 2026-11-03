import RequestProject.Deligne.ArithmeticCartierNativePairingTensor
import RequestProject.Deligne.ComplexSES

/-! Deligne §7.4 immediate actual arithmetic-surface consumer: tensor
multiplicativity of the ORIGINAL negative-Cartier pairing. Pure line
interiors reuse Var2Lines.homCancel/GenDivisor.homSplit (inverse Hom form)
and ComplexSES.homTensorLine, without supplied tensor/Serre/RR endpoints.
These are ordinary maps on the actual chosen arithmetic lambda carriers;
full graded/model/coherence/descent and derived-RGamma identification remain open. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open Module
open scoped TensorProduct
namespace ArithCoh.Deligne
-- Same checked abstraction boundary as ArithmeticPairingExteriorNorm:
-- actual finite-model and native determinant values remain opaque to elaboration.
attribute [local irreducible] integralDeterminantData commonCechFiniteModel arithmeticLambdaIsoMap
  arithmeticPairingNegativeDivisor curveAcyclicQuotientData
section WholePairingReceiver
variable {R U V A B : Type*} [CommRing R]
  [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
private theorem negativePairingReceiverSquare
    (eS : U ≃ₗ[R] A) (eT : V ≃ₗ[R] B) (f : A ≃ₗ[R] B) :
    ∀ x, eT ((eS.trans (f.trans eT.symm)) x) = f (eS x) :=
  fun x => eT.apply_symm_apply (f (eS x))
end WholePairingReceiver

section LineInterior
variable {R : Type*} [CommRing R]
attribute [local instance] free_of_flat_of_isLocalRing
private theorem nativeLineHasRankOne (P : Type*) [AddCommGroup P] [Module R P]
    [Module.Invertible R P] : HasRank (R := R) P 1 := by
  intro p
  rw [rankAtStalk_eq_finrank_tensorProduct]
  exact Module.Invertible.finrank_eq_one _ _
private def nativeLineContract (P : Type*) [AddCommGroup P] [Module R P]
    [Module.Invertible R P] : P ⊗[R] Module.Dual R P ≃ₗ[R] R :=
  (TensorProduct.comm R P (Module.Dual R P)).trans (Module.Invertible.linearEquiv R P)
private def nativeHomCancel (P A B : Type*) [AddCommGroup P] [Module R P]
    [Module.Invertible R P] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] :
    (A →ₗ[R] B) ≃ₗ[R] (P ⊗[R] A →ₗ[R] P ⊗[R] B) :=
  (Module.Invertible.rTensorEquiv A B (nativeLineContract P)).trans
    (LinearEquiv.arrowCongr (TensorProduct.comm R A P) (TensorProduct.comm R B P))
private def nativeHomTensor (A B C D : Type*)
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup B] [Module R B] [Module.Invertible R B]
    [AddCommGroup C] [Module R C] [Module.Invertible R C]
    [AddCommGroup D] [Module R D] [Module.Invertible R D] :
    (A →ₗ[R] C) ⊗[R] (B →ₗ[R] D) ≃ₗ[R] (A ⊗[R] B →ₗ[R] C ⊗[R] D) :=
  homTensorLine (nativeLineHasRankOne C) (nativeLineHasRankOne A)
    (nativeLineHasRankOne D) (nativeLineHasRankOne B)
private def nativeInverseHomSplit {O A B T : Type*}
    [AddCommGroup O] [Module R O] [Module.Invertible R O]
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup B] [Module R B] [Module.Invertible R B]
    [AddCommGroup T] [Module R T] [Module.Invertible R T]
    (m : T ⊗[R] O ≃ₗ[R] A ⊗[R] B) :
    (T →ₗ[R] O) ≃ₗ[R] (A →ₗ[R] O) ⊗[R] (B →ₗ[R] O) :=
  (nativeHomCancel O T O).trans
    ((LinearEquiv.arrowCongr ((TensorProduct.comm R O T).trans m)
      (LinearEquiv.refl R (O ⊗[R] O))).trans
      (nativeHomTensor A B O O).symm)
private theorem nativeHomCancel_tmul (P A B : Type*)
    [AddCommGroup P] [Module R P] [Module.Invertible R P]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (p : P) (a : A) :
    nativeHomCancel P A B f (p ⊗ₜ[R] a) = p ⊗ₜ[R] f a := rfl
private theorem nativeInverseHomSplit_eval {O A B T : Type*}
    [AddCommGroup O] [Module R O] [Module.Invertible R O]
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup B] [Module R B] [Module.Invertible R B]
    [AddCommGroup T] [Module R T] [Module.Invertible R T]
    (m : T ⊗[R] O ≃ₗ[R] A ⊗[R] B) (f : T →ₗ[R] O) (t : T) (o : O) :
    nativeHomTensor A B O O (nativeInverseHomSplit m f) (m (t ⊗ₜ[R] o)) =
      o ⊗ₜ[R] f t := by
  simp only [nativeInverseHomSplit, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.refl_apply]
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul, nativeHomCancel_tmul]

section SplitData
variable {O A B T : Type*}
  [AddCommGroup O] [Module R O] [Module.Invertible R O]
  [AddCommGroup A] [Module R A] [Module.Invertible R A]
  [AddCommGroup B] [Module R B] [Module.Invertible R B]
  [AddCommGroup T] [Module R T] [Module.Invertible R T]
private structure NativeInverseHomSplitData (m : T ⊗[R] O ≃ₗ[R] A ⊗[R] B) where
  equiv : (T →ₗ[R] O) ≃ₗ[R] (A →ₗ[R] O) ⊗[R] (B →ₗ[R] O)
  eval : ∀ (f : T →ₗ[R] O) (t : T) (o : O),
    nativeHomTensor A B O O (equiv f) (m (t ⊗ₜ[R] o)) = o ⊗ₜ[R] f t
private def nativeInverseHomSplitData (m : T ⊗[R] O ≃ₗ[R] A ⊗[R] B) :
    NativeInverseHomSplitData (O := O) (A := A) (B := B) (T := T) m where
  equiv := nativeInverseHomSplit m
  eval := nativeInverseHomSplit_eval m
end SplitData

end LineInterior

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
private abbrev nativeSupportedDet (N : C.X.Modules) (hN : LocallyRankOne N) :=
  (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice
private def actualNegativeNativeHomSplitData (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) := by
  let dO := nativeSupportedDet C E (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)
  let dL := nativeSupportedDet C E L hL
  let dM := nativeSupportedDet C E M hM
  let dT := nativeSupportedDet C E (sheafTensor L M) (sheafTensor_locallyRankOne L M hL hM)
  letI : Module.Invertible (𝓞 K) dO := inferInstance
  letI : Module.Invertible (𝓞 K) dL := inferInstance
  letI : Module.Invertible (𝓞 K) dM := inferInstance
  letI : Module.Invertible (𝓞 K) dT := inferInstance
  exact nativeInverseHomSplitData (O := dO) (A := dL) (B := dM) (T := dT)
    (arithmeticCartierNativeDeterminantTensorEquiv C E L M hL hM)

/-- The actual original native Hom split is produced from the SAME
native determinant-data norm; no balanced-tensor isomorphism is supplied. -/
def arithmeticNegativeCartierNativeHomSplit (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  (actualNegativeNativeHomSplitData C E L M hL hM).equiv

/-- WHOLE native evaluation normalization on every original native f,t,o.
The order o⊗f(t) is retained explicitly; graded coherence is separate. -/
def arithmeticNegativeCartierNativeHomSplit_eval (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  (actualNegativeNativeHomSplitData C E L M hL hM).eval

private def actualNegativePairingTensorTarget (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    (arithmeticPairingLine C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
      (locallyRankOne_twistDownUnit E) hL) ⊗[𝓞 K]
    (arithmeticPairingLine C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) M
      (locallyRankOne_twistDownUnit E) hM) ≃ₗ[𝓞 K]
    ((nativeSupportedDet C E L hL →ₗ[𝓞 K]
      nativeSupportedDet C E (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)) ⊗[𝓞 K]
    (nativeSupportedDet C E M hM →ₗ[𝓞 K]
      nativeSupportedDet C E (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))) :=
  TensorProduct.congr (arithmeticPairingNegativeHomNorm C E L hL)
    (arithmeticPairingNegativeHomNorm C E M hM)

/-- Actual ordinary §7.4 pairing tensor map with first slot I_E=O(-E).
Every native determinant/tensor arrow is produced from original C/E/L/M. -/
def arithmeticNegativeCartierPairingTensor (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  (arithmeticPairingNegativeHomNorm C E (sheafTensor L M)
    (sheafTensor_locallyRankOne L M hL hM)).trans
    ((arithmeticNegativeCartierNativeHomSplit C E L M hL hM).trans
      (actualNegativePairingTensorTarget C E L M hL hM).symm)

/-- WHOLE actual arithmetic pairing/native-Hom square on every source
pairing vector, with the SAME geometric native determinant norm. -/
def arithmeticNegativeCartierPairingTensor_square (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) := by
  have h := negativePairingReceiverSquare
    (arithmeticPairingNegativeHomNorm C E (sheafTensor L M)
      (sheafTensor_locallyRankOne L M hL hM))
    (actualNegativePairingTensorTarget C E L M hL hM)
    (arithmeticNegativeCartierNativeHomSplit C E L M hL hM)
  exact h

end ArithCoh.Deligne
