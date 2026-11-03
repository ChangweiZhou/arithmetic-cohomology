import RequestProject.Deligne.ArithmeticBalancedNegativeTwist
/-! Deligne §7.4: original arithmetic negative-twist cube.
The line interiors narrowly reuse DetPairing.cubeLeft/cubeSwap, with X=R
removed by literal unit isomorphisms, and the already qualified nonfree-line
Hom tensor/cancellation maps. All actual inputs are produced from C/E/L/N:
original nonacyclic insertion, the normalized balanced original sheaf map,
and the SAME actual native determinant-data norm. No independent CBun bundles
or supplied cube/Serre/Mumford/RR comparison are accepted.

This constructs the ORDINARY actual step P(L,N(-E)) → P(L,N)⊗P(I_E,L),
with whole unit/normalization square. It does not assert full graded/model/
embedding/base-change/iterated-divisor coherence, intrinsic Ic² or finalRR.
Original finite-projective complex TERMS retain H1/torsion. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.PairingMaps
open scoped TensorProduct
namespace ArithCoh.Deligne
attribute [local irreducible] integralDeterminantData commonCechFiniteModel arithmeticLambdaIsoMap
  arithmeticPairingNegativeDivisor curveAcyclicQuotientData arithmeticBalancedNegativeTwist
section CubeInterior
variable {R : Type*} [CommRing R]
attribute [local instance] free_of_flat_of_isLocalRing
private theorem cubeLineRank (P : Type*) [AddCommGroup P] [Module R P]
    [Module.Invertible R P] : HasRank (R := R) P 1 := by
  intro p
  rw [rankAtStalk_eq_finrank_tensorProduct]
  exact Module.Invertible.finrank_eq_one _ _
private def cubeHomTensor (A B C D : Type*)
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup B] [Module R B] [Module.Invertible R B]
    [AddCommGroup C] [Module R C] [Module.Invertible R C]
    [AddCommGroup D] [Module R D] [Module.Invertible R D] :
    (A →ₗ[R] C) ⊗[R] (B →ₗ[R] D) ≃ₗ[R] (A ⊗[R] B →ₗ[R] C ⊗[R] D) :=
  homTensorLine (cubeLineRank C) (cubeLineRank A) (cubeLineRank D) (cubeLineRank B)
private def cubeHomCancel (P A B : Type*) [AddCommGroup P] [Module R P]
    [Module.Invertible R P] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] :
    (A →ₗ[R] B) ≃ₗ[R] (P ⊗[R] A →ₗ[R] P ⊗[R] B) :=
  (Module.Invertible.rTensorEquiv A B
    ((TensorProduct.comm R P (Module.Dual R P)).trans (Module.Invertible.linearEquiv R P))).trans
    (LinearEquiv.arrowCongr (TensorProduct.comm R A P) (TensorProduct.comm R B P))
private def cubeRearr (A B C : Type*) [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] :
    (A ⊗[R] B) ⊗[R] C ≃ₗ[R] (A ⊗[R] C) ⊗[R] B :=
  (TensorProduct.assoc R A B C).trans ((TensorProduct.congr (LinearEquiv.refl R A)
    (TensorProduct.comm R B C)).trans (TensorProduct.assoc R A C B).symm)

-- The actual CrossEffectLine has its original order (A⊗B∨)⊗(D∨⊗O).
private def cubePairingHom (A B D O : Type*)
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup B] [Module R B] [Module.Invertible R B]
    [AddCommGroup D] [Module R D] [Module.Invertible R D]
    [AddCommGroup O] [Module R O] [Module.Invertible R O] :
    CrossEffectLine R A B D O ≃ₗ[R] (D ⊗[R] B →ₗ[R] A ⊗[R] O) :=
  (TensorProduct.congr (homInvEquiv B A).symm
    ((TensorProduct.comm R (Module.Dual R D) O).trans (homInvEquiv D O).symm)).trans
    ((cubeHomTensor B D A O).trans
      (LinearEquiv.arrowCongr (TensorProduct.comm R B D) (LinearEquiv.refl R _)))

-- Exact line interior of DetPairing.cubeLeft, with the superfluous X=R
-- tensor unit removed by the literal unit isomorphisms.
private def cubeInsertion {A B C O Bp Cp Nb Nc : Type*}
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup B] [Module R B] [Module.Invertible R B]
    [AddCommGroup C] [Module R C] [Module.Invertible R C]
    [AddCommGroup O] [Module R O] [Module.Invertible R O]
    [AddCommGroup Bp] [Module R Bp] [AddCommGroup Cp] [Module R Cp]
    [AddCommGroup Nb] [Module R Nb] [Module.Invertible R Nb]
    [AddCommGroup Nc] [Module R Nc] [Module.Invertible R Nc]
    (aB : Bp ≃ₗ[R] B ⊗[R] Nb) (aC : Cp ≃ₗ[R] C ⊗[R] Nc) :
    (A ⊗[R] Bp →ₗ[R] Cp ⊗[R] O) ≃ₗ[R]
      (A ⊗[R] B →ₗ[R] C ⊗[R] O) ⊗[R] (Nb →ₗ[R] Nc) :=
  (LinearEquiv.arrowCongr ((TensorProduct.congr (LinearEquiv.refl R A) aB).trans
      (TensorProduct.assoc R A B Nb).symm)
    ((TensorProduct.congr aC (LinearEquiv.refl R O)).trans (cubeRearr C Nc O))).trans
    (cubeHomTensor (A ⊗[R] B) Nb (C ⊗[R] O) Nc).symm

-- Exact DetPairing.cubeSwap interior, consuming the produced native norm.
private def cubeNativeSwap {Na Nb Nc No : Type*}
    [AddCommGroup Na] [Module R Na] [AddCommGroup Nb] [Module R Nb]
    [AddCommGroup Nc] [Module R Nc] [AddCommGroup No] [Module R No]
    [Module.Invertible R Nb] [Module.Invertible R No]
    (m : Nc ⊗[R] No ≃ₗ[R] Na ⊗[R] Nb) :
    (Nb →ₗ[R] Nc) ≃ₗ[R] (No →ₗ[R] Na) :=
  (cubeHomCancel No Nb Nc).trans
    ((LinearEquiv.arrowCongr (TensorProduct.comm R No Nb) (TensorProduct.comm R No Nc)).trans
      ((LinearEquiv.arrowCongr (LinearEquiv.refl R _) (m.trans (TensorProduct.comm R Na Nb))).trans
        (cubeHomCancel Nb No Na).symm))
private def cubeEnd (P : Type*) [AddCommGroup P] [Module R P] [Module.Invertible R P] :
    (P →ₗ[R] P) ≃ₗ[R] R :=
  (homInvEquiv P P).trans ((TensorProduct.comm R P (Module.Dual R P)).trans
    (Module.Invertible.linearEquiv R P))
private def cubeHomContraction (A O : Type*)
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup O] [Module R O] [Module.Invertible R O] :
    (O →ₗ[R] A) ⊗[R] (A →ₗ[R] O) ≃ₗ[R] R :=
  (cubeHomTensor O A A O).trans
    ((LinearEquiv.arrowCongr (LinearEquiv.refl R _)
      (TensorProduct.comm R A O)).trans (cubeEnd (O ⊗[R] A)))
private def cubeNegative {Pm Pp T Q : Type*}
    [AddCommMonoid Pm] [Module R Pm] [AddCommMonoid Pp] [Module R Pp]
    [AddCommMonoid T] [Module R T] [AddCommMonoid Q] [Module R Q]
    (u : Pp ≃ₗ[R] Pm ⊗[R] T) (c : T ⊗[R] Q ≃ₗ[R] R) :
    Pm ≃ₗ[R] Pp ⊗[R] Q :=
  (TensorProduct.rid R Pm).symm.trans
    ((TensorProduct.congr (LinearEquiv.refl R Pm) c.symm).trans
      ((TensorProduct.assoc R Pm T Q).symm.trans
        (TensorProduct.congr u.symm (LinearEquiv.refl R Q))))
end CubeInterior
end ArithCoh.Deligne
namespace ArithCoh.Deligne
section CubeWholeSquare
variable {R Pm Pp T Q : Type*} [CommRing R]
  [AddCommMonoid Pm] [Module R Pm] [AddCommMonoid Pp] [Module R Pp]
  [AddCommMonoid T] [Module R T] [AddCommMonoid Q] [Module R Q]
private theorem cubeNegative_square (u : Pp ≃ₗ[R] Pm ⊗[R] T)
    (c : T ⊗[R] Q ≃ₗ[R] R) (x : Pm) :
    TensorProduct.congr u (LinearEquiv.refl R Q) (cubeNegative u c x) =
    (TensorProduct.assoc R Pm T Q).symm (x ⊗ₜ[R] c.symm 1) := by
  let e := TensorProduct.congr u.symm (LinearEquiv.refl R Q)
  change e.symm (e _) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl
end CubeWholeSquare
end ArithCoh.Deligne
namespace ArithCoh.Deligne
attribute [local irreducible] integralDeterminantData commonCechFiniteModel arithmeticLambdaIsoMap
  arithmeticPairingNegativeDivisor curveAcyclicQuotientData arithmeticBalancedNegativeTwist
  arithmeticBalancedNegativeTwistLambda arithmeticBalancedNegativeInsertion
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
private def actualPairingToHom :=
  cubePairingHom (R := 𝓞 K)
    (arithmeticLambdaLine C (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN))
    (arithmeticLambdaLine C N hN) (arithmeticLambdaLine C L hL)
    (arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
private def actualBalancedCubeInsertionHom :=
  cubeInsertion (R := 𝓞 K)
    (A := arithmeticLambdaLine C L hL)
    (B := arithmeticLambdaLine C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN))
    (C := arithmeticLambdaLine C (sheafTensor L (twistDown E.ι N))
      (sheafTensor_locallyRankOne L _ hL (locallyRankOne_twistDown E.ι N E.cartier hN)))
    (O := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (Bp := arithmeticLambdaLine C N hN)
    (Cp := arithmeticLambdaLine C (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN))
    (Nb := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
    (Nc := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E (sheafTensor L N)
      (hN := sheafTensor_locallyRankOne L N hL hN)).lattice)
    (arithmeticInsertion C E N hN).symm
    (arithmeticBalancedNegativeInsertion C E L N hL hN).symm
private def actualNegativeCubeInsertion :=
  (actualPairingToHom C L N hL hN).trans
    ((actualBalancedCubeInsertionHom C E L N hL hN).trans
      (TensorProduct.congr
        (actualPairingToHom C L (twistDown E.ι N) hL
          (locallyRankOne_twistDown E.ι N E.cartier hN)).symm
        (LinearEquiv.refl (𝓞 K) _)))
private def actualNegativeCubeContraction := by
  let hT := sheafTensor_locallyRankOne L N hL hN
  let DO : Type := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (SheafOfModules.unit C.X.ringCatSheaf) (hN := locallyRankOne_unit C.X)).lattice
  let DL : Type := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E L (hN := hL)).lattice
  let DN : Type := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice
  let DT : Type := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (sheafTensor L N) (hN := hT)).lattice
  let m : DT ⊗[𝓞 K] DO ≃ₗ[𝓞 K] DL ⊗[𝓞 K] DN :=
    arithmeticCartierNativeDeterminantTensorEquiv C E L N hL hN
  let t : (DN →ₗ[𝓞 K] DT) ≃ₗ[𝓞 K] (DO →ₗ[𝓞 K] DL) :=
    cubeNativeSwap (R := 𝓞 K) (Na := DL) (Nb := DN) (Nc := DT) (No := DO) m
  exact (TensorProduct.congr t (arithmeticPairingNegativeHomNorm C E L hL)).trans
    (cubeHomContraction (R := 𝓞 K) DL DO)

/-- Actual ordinary negative-twist cube, using the original nonacyclic
insertion, balanced sheaf map and SAME geometric native determinant norm.
No cube/Serre/Mumford/RR compatibility map is supplied as a premise. -/
def arithmeticNegativeTwistCube :=
  cubeNegative (R := 𝓞 K) (actualNegativeCubeInsertion C E L N hL hN)
    (actualNegativeCubeContraction C E L N hL hN)
/-- EVERY-vector normalization of the SAME actual cube: applying the
original insertion cross-effect to its first factor gives the literal inverse
native contraction of 1, with the fixed tensor order and no correcting scalar. -/
def arithmeticNegativeTwistCube_square :=
  cubeNegative_square (R := 𝓞 K) (actualNegativeCubeInsertion C E L N hL hN)
    (actualNegativeCubeContraction C E L N hL hN)
end ArithCoh.Deligne
