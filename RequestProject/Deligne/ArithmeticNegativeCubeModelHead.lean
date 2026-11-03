import RequestProject.Deligne.ArithmeticNegativeInsertionModelCoherence
/-! Deligne7.4 immediate actual cube consumer: original nonacyclic and
normalized balanced insertions recomputed on FIVE independently chosen true
models. The WHOLE head square is proved on EVERY actual Hom vector; the native
norm-Hom factor is fixed. Both insertion squares and all native line instances
are PRODUCED internally, never endpoint hypotheses. Full cube/iteration,
graded/cover/base-change descent, Ic2/9.9, independent Mumford12, derivedRΓ
and SAME-map metrics remain separate open obligations. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open scoped TensorProduct
namespace ArithCoh.Deligne
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
open Module ArithCoh.DRR.PairingMaps
universe u
section CubeInterior
variable {R : Type*} [CommRing R]
attribute [local instance] free_of_flat_of_isLocalRing
private theorem modelCubeLineRank (P : Type*) [AddCommGroup P] [Module R P]
    [Module.Invertible R P] : HasRank (R := R) P 1 := by
  intro p
  rw [rankAtStalk_eq_finrank_tensorProduct]
  exact Module.Invertible.finrank_eq_one _ _
private def modelCubeHomTensor (A B C D : Type*)
    [AddCommMonoid A] [Module R A] [Module.Invertible R A]
    [AddCommMonoid B] [Module R B] [Module.Invertible R B]
    [AddCommMonoid C] [Module R C] [Module.Invertible R C]
    [AddCommMonoid D] [Module R D] [Module.Invertible R D] :
    (A →ₗ[R] C) ⊗[R] (B →ₗ[R] D) ≃ₗ[R] (A ⊗[R] B →ₗ[R] C ⊗[R] D) :=
  letI : AddCommGroup A := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup B := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup C := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup R
  homTensorLine (modelCubeLineRank (R := R) C) (modelCubeLineRank (R := R) A) (modelCubeLineRank (R := R) D) (modelCubeLineRank (R := R) B)
private def modelCubeHomCancel (P A B : Type*) [AddCommMonoid P] [Module R P]
    [Module.Invertible R P] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] :
    (A →ₗ[R] B) ≃ₗ[R] (P ⊗[R] A →ₗ[R] P ⊗[R] B) :=
  (Module.Invertible.rTensorEquiv A B
    ((TensorProduct.comm R P (Module.Dual R P)).trans (Module.Invertible.linearEquiv R P))).trans
    (LinearEquiv.arrowCongr (TensorProduct.comm R A P) (TensorProduct.comm R B P))
private def modelCubeRearr (A B C : Type*) [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C] :
    (A ⊗[R] B) ⊗[R] C ≃ₗ[R] (A ⊗[R] C) ⊗[R] B :=
  (TensorProduct.assoc R A B C).trans ((TensorProduct.congr (LinearEquiv.refl R A)
    (TensorProduct.comm R B C)).trans (TensorProduct.assoc R A C B).symm)

-- Exact line interior of DetPairing.modelCubeLeft, with the superfluous X=R
-- tensor unit removed by the literal unit isomorphisms.
private def modelCubeInsertion {A B C O Bp Cp Nb Nc : Type*}
    [AddCommMonoid A] [Module R A] [Module.Invertible R A]
    [AddCommMonoid B] [Module R B] [Module.Invertible R B]
    [AddCommMonoid C] [Module R C] [Module.Invertible R C]
    [AddCommMonoid O] [Module R O] [Module.Invertible R O]
    [AddCommMonoid Bp] [Module R Bp] [AddCommMonoid Cp] [Module R Cp]
    [AddCommMonoid Nb] [Module R Nb] [Module.Invertible R Nb]
    [AddCommMonoid Nc] [Module R Nc] [Module.Invertible R Nc]
    (aB : Bp ≃ₗ[R] B ⊗[R] Nb) (aC : Cp ≃ₗ[R] C ⊗[R] Nc) :
    (A ⊗[R] Bp →ₗ[R] Cp ⊗[R] O) ≃ₗ[R]
      (A ⊗[R] B →ₗ[R] C ⊗[R] O) ⊗[R] (Nb →ₗ[R] Nc) :=
  (LinearEquiv.arrowCongr ((TensorProduct.congr (LinearEquiv.refl R A) aB).trans
      (TensorProduct.assoc R A B Nb).symm)
    ((TensorProduct.congr aC (LinearEquiv.refl R O)).trans (modelCubeRearr C Nc O))).trans
    (modelCubeHomTensor (A ⊗[R] B) Nb (C ⊗[R] O) Nc).symm

end CubeInterior

section ModelCubeNaturality
variable {R : Type*} [CommRing R]
section HomTensor
variable {A B C D A' B' C' D' : Type u}
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
  [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
  [AddCommMonoid A'] [Module R A'] [AddCommMonoid B'] [Module R B']
  [AddCommMonoid C'] [Module R C'] [AddCommMonoid D'] [Module R D']
  [Module.Invertible R A] [Module.Invertible R B] [Module.Invertible R C] [Module.Invertible R D]
  [Module.Invertible R A'] [Module.Invertible R B'] [Module.Invertible R C'] [Module.Invertible R D']

/-- The existing tensor-of-Hom equivalence respects actual line changes. -/
private theorem modelCubeHomTensor_natural (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B')
    (c : C ≃ₗ[R] C') (d : D ≃ₗ[R] D') :
    (TensorProduct.congr (LinearEquiv.arrowCongr a c) (LinearEquiv.arrowCongr b d)).trans
      (modelCubeHomTensor A' B' C' D') =
    (modelCubeHomTensor A B C D).trans
      (LinearEquiv.arrowCongr (TensorProduct.congr a b) (TensorProduct.congr c d)) := by
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext' fun f g => ?_
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp [modelCubeHomTensor, homTensorLine_tmul, LinearEquiv.arrowCongr_apply]

/-- Inverse tensor-of-Hom transport, needed by the left cube assembly. -/
private theorem modelCubeHomTensor_symm_natural (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B')
    (c : C ≃ₗ[R] C') (d : D ≃ₗ[R] D') :
    (LinearEquiv.arrowCongr (TensorProduct.congr a b) (TensorProduct.congr c d)).trans
      (modelCubeHomTensor A' B' C' D').symm =
    (modelCubeHomTensor A B C D).symm.trans
      (TensorProduct.congr (LinearEquiv.arrowCongr a c) (LinearEquiv.arrowCongr b d)) := by
  apply LinearEquiv.ext
  intro F
  apply (modelCubeHomTensor A' B' C' D').injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change _ = ((TensorProduct.congr (LinearEquiv.arrowCongr a c)
    (LinearEquiv.arrowCongr b d)).trans (modelCubeHomTensor A' B' C' D'))
      ((modelCubeHomTensor A B C D).symm F)
  rw [modelCubeHomTensor_natural]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

end HomTensor
section CubeLeft
variable {La Lb Lab LO LbE LabE La' Lb' Lab' LO' LbE' LabE' Nb Nab : Type u}
  [AddCommMonoid La] [Module R La] [AddCommMonoid Lb] [Module R Lb]
  [AddCommMonoid Lab] [Module R Lab] [AddCommMonoid LO] [Module R LO]
  [AddCommMonoid LbE] [Module R LbE] [AddCommMonoid LabE] [Module R LabE]
  [AddCommMonoid La'] [Module R La'] [AddCommMonoid Lb'] [Module R Lb']
  [AddCommMonoid Lab'] [Module R Lab'] [AddCommMonoid LO'] [Module R LO']
  [AddCommMonoid LbE'] [Module R LbE'] [AddCommMonoid LabE'] [Module R LabE']
  [AddCommMonoid Nb] [Module R Nb] [AddCommMonoid Nab] [Module R Nab]
  [Module.Invertible R La] [Module.Invertible R Lb] [Module.Invertible R Lab] [Module.Invertible R LO]
  [Module.Invertible R La'] [Module.Invertible R Lb'] [Module.Invertible R Lab'] [Module.Invertible R LO']
  [Module.Invertible R Nb] [Module.Invertible R Nab]

/-- The left cube assembly transports precisely the pairing factor under
actual model changes; the original divisor norm factor is unchanged. -/
private def modelCubeInsertionStatement (φa : La ≃ₗ[R] La') (φb : Lb ≃ₗ[R] Lb')
    (φab : Lab ≃ₗ[R] Lab') (φO : LO ≃ₗ[R] LO')
    (φbE : LbE ≃ₗ[R] LbE') (φabE : LabE ≃ₗ[R] LabE')
    (aB : LbE ≃ₗ[R] Lb ⊗[R] Nb) (aAB : LabE ≃ₗ[R] Lab ⊗[R] Nab)
    (aB' : LbE' ≃ₗ[R] Lb' ⊗[R] Nb) (aAB' : LabE' ≃ₗ[R] Lab' ⊗[R] Nab)
    (F : La ⊗[R] LbE →ₗ[R] LabE ⊗[R] LO) : Prop :=
    modelCubeInsertion aB' aAB' (LinearEquiv.arrowCongr (TensorProduct.congr φa φbE)
      (TensorProduct.congr φabE φO) F) =
    TensorProduct.congr
      (LinearEquiv.arrowCongr (TensorProduct.congr φa φb) (TensorProduct.congr φab φO))
      (LinearEquiv.refl R _) (modelCubeInsertion aB aAB F)

private theorem modelCubeInsertion_natural (φa : La ≃ₗ[R] La') (φb : Lb ≃ₗ[R] Lb')
    (φab : Lab ≃ₗ[R] Lab') (φO : LO ≃ₗ[R] LO')
    (φbE : LbE ≃ₗ[R] LbE') (φabE : LabE ≃ₗ[R] LabE')
    (aB : LbE ≃ₗ[R] Lb ⊗[R] Nb) (aAB : LabE ≃ₗ[R] Lab ⊗[R] Nab)
    (aB' : LbE' ≃ₗ[R] Lb' ⊗[R] Nb) (aAB' : LabE' ≃ₗ[R] Lab' ⊗[R] Nab)
    (hB : ∀ y, aB' (φbE y) = TensorProduct.congr φb (LinearEquiv.refl R _) (aB y))
    (hAB : ∀ y, aAB' (φabE y) = TensorProduct.congr φab (LinearEquiv.refl R _) (aAB y))
    (F : La ⊗[R] LbE →ₗ[R] LabE ⊗[R] LO) :
    modelCubeInsertion aB' aAB' (LinearEquiv.arrowCongr (TensorProduct.congr φa φbE)
      (TensorProduct.congr φabE φO) F) =
    TensorProduct.congr
      (LinearEquiv.arrowCongr (TensorProduct.congr φa φb) (TensorProduct.congr φab φO))
      (LinearEquiv.refl R _) (modelCubeInsertion aB aAB F) := by
  let ψ := TensorProduct.congr φa φb
  let χ := TensorProduct.congr φab φO
  let α := (TensorProduct.congr (LinearEquiv.refl R La) aB).trans
    (TensorProduct.assoc R La Lb Nb).symm
  let α' := (TensorProduct.congr (LinearEquiv.refl R La') aB').trans
    (TensorProduct.assoc R La' Lb' Nb).symm
  let β := (TensorProduct.congr aAB (LinearEquiv.refl R LO)).trans (modelCubeRearr Lab Nab LO)
  let β' := (TensorProduct.congr aAB' (LinearEquiv.refl R LO')).trans (modelCubeRearr Lab' Nab LO')
  let φH : (La ⊗[R] Lb →ₗ[R] Lab ⊗[R] LO) ≃ₗ[R]
      (La' ⊗[R] Lb' →ₗ[R] Lab' ⊗[R] LO') := LinearEquiv.arrowCongr ψ χ
  have hα : (TensorProduct.congr φa φbE).trans α' =
      α.trans (TensorProduct.congr ψ (LinearEquiv.refl R _)) := by
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun a be => ?_)
    simp only [α, α', LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, hB]
    generalize aB be = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, hz, hw]
    | tmul b q => simp [ψ]
  have hβ : (TensorProduct.congr φabE φO).trans β' =
      β.trans (TensorProduct.congr χ (LinearEquiv.refl R _)) := by
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun abe o => ?_)
    simp only [β, β', LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, hAB]
    generalize aAB abe = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]
    | tmul ab q => simp [modelCubeRearr, χ]
  have key : LinearEquiv.arrowCongr α' β'
      (LinearEquiv.arrowCongr (TensorProduct.congr φa φbE) (TensorProduct.congr φabE φO) F) =
      LinearEquiv.arrowCongr (TensorProduct.congr ψ (LinearEquiv.refl R _))
        (TensorProduct.congr χ (LinearEquiv.refl R _)) (LinearEquiv.arrowCongr α β F) := by
    change LinearEquiv.arrowCongr ((TensorProduct.congr φa φbE).trans α')
      ((TensorProduct.congr φabE φO).trans β') F = _
    rw [hα, hβ]
    rfl
  have hid : LinearEquiv.arrowCongr (LinearEquiv.refl R Nb)
      (LinearEquiv.refl R Nab) =
      LinearEquiv.refl R (Nb →ₗ[R] Nab) := by
    apply LinearEquiv.ext
    intro f
    apply LinearMap.ext
    intro x
    rfl
  have hn := LinearEquiv.congr_fun
    (modelCubeHomTensor_symm_natural ψ (LinearEquiv.refl R Nb)
      χ (LinearEquiv.refl R Nab)) (LinearEquiv.arrowCongr α β F)
  simp only [LinearEquiv.trans_apply, hid] at hn
  simp only [modelCubeInsertion, LinearEquiv.trans_apply]
  rw [key]
  exact hn


private theorem modelCubeInsertion_natural_closed (φa : La ≃ₗ[R] La') (φb : Lb ≃ₗ[R] Lb')
    (φab : Lab ≃ₗ[R] Lab') (φO : LO ≃ₗ[R] LO')
    (φbE : LbE ≃ₗ[R] LbE') (φabE : LabE ≃ₗ[R] LabE')
    (aB : LbE ≃ₗ[R] Lb ⊗[R] Nb) (aAB : LabE ≃ₗ[R] Lab ⊗[R] Nab)
    (aB' : LbE' ≃ₗ[R] Lb' ⊗[R] Nb) (aAB' : LabE' ≃ₗ[R] Lab' ⊗[R] Nab)
    (hB : ∀ y, aB' (φbE y) = TensorProduct.congr φb (LinearEquiv.refl R _) (aB y))
    (hAB : ∀ y, aAB' (φabE y) = TensorProduct.congr φab (LinearEquiv.refl R _) (aAB y))
    (F : La ⊗[R] LbE →ₗ[R] LabE ⊗[R] LO) :
    modelCubeInsertionStatement φa φb φab φO φbE φabE aB aAB aB' aAB' F :=
  modelCubeInsertion_natural φa φb φab φO φbE φabE aB aAB aB' aAB' hB hAB F

end CubeLeft
end ModelCubeNaturality

private theorem inverseInsertion_square {R A A' B B' Q : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid A'] [Module R A']
    [AddCommMonoid B] [Module R B] [AddCommMonoid B'] [Module R B']
    [AddCommMonoid Q] [Module R Q]
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B')
    (i : A ⊗[R] Q ≃ₗ[R] B) (j : A' ⊗[R] Q ≃ₗ[R] B')
    (h : i.trans b = (TensorProduct.congr a (LinearEquiv.refl R Q)).trans j)
    (y : B) : j.symm (b y) = TensorProduct.congr a (LinearEquiv.refl R Q) (i.symm y) := by
  apply j.injective
  rw [LinearEquiv.apply_symm_apply]
  have hx := congrArg (fun e => e (i.symm y)) h
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hx

def arithmeticNegativeCubeModelHead (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
  modelCubeInsertion (R := 𝓞 K)
    (A := arithmeticLambdaLine C L hL)
    (B := arithmeticLambdaLineOfModel C M) (Bp := arithmeticLambdaLineOfModel C T)
    (C := arithmeticLambdaLineOfModel C B) (Cp := arithmeticLambdaLineOfModel C V)
    (O := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (Nb := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
    (Nc := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (sheafTensor L N) (hN := sheafTensor_locallyRankOne L N hL hN)).lattice)
    (arithmeticInsertionOnModels C E N hN M T).symm
    (arithmeticBalancedInsertionOnModels C E L N hL hN B Q V).symm

private def modelHomPairChange {R A B C D A' B' C' D' : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
    [AddCommMonoid A'] [Module R A'] [AddCommMonoid B'] [Module R B']
    [AddCommMonoid C'] [Module R C'] [AddCommMonoid D'] [Module R D']
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (c : C ≃ₗ[R] C') (d : D ≃ₗ[R] D') :
    (A ⊗[R] B →ₗ[R] C ⊗[R] D) ≃ₗ[R] (A' ⊗[R] B' →ₗ[R] C' ⊗[R] D') :=
  LinearEquiv.arrowCongr (TensorProduct.congr a b) (TensorProduct.congr c d)

def arithmeticNegativeCubeHomChange (L : C.X.Modules) (hL : LocallyRankOne L)
    {N Q : C.X.Modules} (M P : arithmeticLineModel C N) (T U : arithmeticLineModel C Q) :=
  modelHomPairChange (R := 𝓞 K)
    (A := arithmeticLambdaLine C L hL) (A' := arithmeticLambdaLine C L hL)
    (B := arithmeticLambdaLineOfModel C M) (B' := arithmeticLambdaLineOfModel C P)
    (C := arithmeticLambdaLineOfModel C T) (C' := arithmeticLambdaLineOfModel C U)
    (D := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (D' := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (LinearEquiv.refl (𝓞 K) _) (arithmeticLambdaModelComparison C M P)
    (arithmeticLambdaModelComparison C T U) (LinearEquiv.refl (𝓞 K) _)

abbrev arithmeticNegativeCubeNormHom (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N) :=
  (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice →ₗ[𝓞 K]
    (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (sheafTensor L N) (hN := sheafTensor_locallyRankOne L N hL hN)).lattice

-- The WHOLE actual cube head, recomputed on every genuine model in its two
-- original nonacyclic insertion arrows. This does not assume either square.
private theorem modelLatticeInvertible {R F : Type*} [CommRing R] [Field F]
    [Algebra R F] [FaithfulSMul R F] (I : (Submodule R F)ˣ) :
    Module.Invertible R I :=
  Module.Invertible.left (Submodule.tensorInvEquiv I)

private theorem modelLambdaInvertible {R F : Type*} [CommRing R] [Field F]
    [Algebra R F] [FaithfulSMul R F] (I J : (Submodule R F)ˣ) :
    Module.Invertible R (LambdaLine I J) := by
  letI : Module.Invertible R (I * J⁻¹ : (Submodule R F)ˣ) :=
    Module.Invertible.left (Submodule.tensorInvEquiv (I * J⁻¹))
  exact Module.Invertible.congr (lambdaLatticeEquiv I J).symm

private def originalUnitModelInvertible :=
  let O := commonCechFiniteModel C.toProjectiveFlatRelativeCurve
    (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)
  modelLambdaInvertible (R := 𝓞 K) (F := K)
    (integralDeterminantData (𝓞 K) K O.P0).lattice
    (integralDeterminantData (𝓞 K) K O.P1).lattice

private def originalQuotientLatticeInvertible (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  modelLatticeInvertible (R := 𝓞 K) (F := K)
    (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice

private def originalModelInvertible {N : C.X.Modules} (M : arithmeticLineModel C N) :=
  modelLambdaInvertible (R := 𝓞 K) (F := K)
    (integralDeterminantData (𝓞 K) K M.P0).lattice
    (integralDeterminantData (𝓞 K) K M.P1).lattice

private def originalCommonModelInvertible (N : C.X.Modules) (hN : LocallyRankOne N) :=
  originalModelInvertible C (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN)

private def originalInsertionInverseModelSquare (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N) :=
  inverseInsertion_square (R := 𝓞 K)
    (A := arithmeticLambdaLineOfModel C M) (A' := arithmeticLambdaLineOfModel C P)
    (B := arithmeticLambdaLineOfModel C T) (B' := arithmeticLambdaLineOfModel C U)
    (Q := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
    (arithmeticLambdaModelComparison C M P) (arithmeticLambdaModelComparison C T U)
    (arithmeticInsertionOnModels C E N hN M T) (arithmeticInsertionOnModels C E N hN P U)
    (arithmeticInsertionOnModels_square C E N hN M P T U)

private def originalBalancedInverseModelSquare (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :=
  inverseInsertion_square (R := 𝓞 K)
    (A := arithmeticLambdaLineOfModel C B) (A' := arithmeticLambdaLineOfModel C D)
    (B := arithmeticLambdaLineOfModel C V) (B' := arithmeticLambdaLineOfModel C W)
    (Q := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (sheafTensor L N) (hN := sheafTensor_locallyRankOne L N hL hN)).lattice)
    (arithmeticLambdaModelComparison C B D) (arithmeticLambdaModelComparison C V W)
    (arithmeticBalancedInsertionOnModels C E L N hL hN B Q V)
    (arithmeticBalancedInsertionOnModels C E L N hL hN D S W)
    (arithmeticBalancedInsertionOnModels_square C E L N hL hN B D Q S V W)

private def actualCubeHeadModelProof (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N))
    (F : arithmeticLambdaLine C L hL ⊗[𝓞 K] arithmeticLambdaLineOfModel C T →ₗ[𝓞 K]
      arithmeticLambdaLineOfModel C V ⊗[𝓞 K]
        arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))  :=
  let hB := originalInsertionInverseModelSquare C E N hN M P T U
  let hAB := originalBalancedInverseModelSquare C E L N hL hN B D Q S V W
  letI := originalModelInvertible C M
  letI := originalModelInvertible C P
  letI := originalModelInvertible C B
  letI := originalModelInvertible C D
  letI := originalCommonModelInvertible C L hL
  letI := originalUnitModelInvertible C
  letI := originalQuotientLatticeInvertible C E N hN
  letI := originalQuotientLatticeInvertible C E (sheafTensor L N)
    (sheafTensor_locallyRankOne L N hL hN)
  modelCubeInsertion_natural_closed (R := 𝓞 K)
    (La := arithmeticLambdaLine C L hL) (La' := arithmeticLambdaLine C L hL)
    (Lb := arithmeticLambdaLineOfModel C M) (Lb' := arithmeticLambdaLineOfModel C P)
    (Lab := arithmeticLambdaLineOfModel C B) (Lab' := arithmeticLambdaLineOfModel C D)
    (LO := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (LO' := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (LbE := arithmeticLambdaLineOfModel C T) (LbE' := arithmeticLambdaLineOfModel C U)
    (LabE := arithmeticLambdaLineOfModel C V) (LabE' := arithmeticLambdaLineOfModel C W)
    (Nb := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
    (Nab := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (sheafTensor L N) (hN := sheafTensor_locallyRankOne L N hL hN)).lattice)
    (LinearEquiv.refl (𝓞 K) _) (arithmeticLambdaModelComparison C M P) (arithmeticLambdaModelComparison C B D)
    (LinearEquiv.refl (𝓞 K) _) (arithmeticLambdaModelComparison C T U) (arithmeticLambdaModelComparison C V W)
    (arithmeticInsertionOnModels C E N hN M T).symm
    (arithmeticBalancedInsertionOnModels C E L N hL hN B Q V).symm
    (arithmeticInsertionOnModels C E N hN P U).symm
    (arithmeticBalancedInsertionOnModels C E L N hL hN D S W).symm hB hAB F
def arithmeticNegativeCubeModelHeadSquare (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) : Prop :=
  ∀ (F :arithmeticLambdaLine C L hL ⊗[𝓞 K] arithmeticLambdaLineOfModel C T →ₗ[𝓞 K]
      arithmeticLambdaLineOfModel C V ⊗[𝓞 K]
        arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)),
  letI := originalModelInvertible C M
  letI := originalModelInvertible C P
  letI := originalModelInvertible C B
  letI := originalModelInvertible C D
  letI := originalCommonModelInvertible C L hL
  letI := originalUnitModelInvertible C
  letI := originalQuotientLatticeInvertible C E N hN
  letI := originalQuotientLatticeInvertible C E (sheafTensor L N)
    (sheafTensor_locallyRankOne L N hL hN)
  modelCubeInsertionStatement (R := 𝓞 K)
    (La := arithmeticLambdaLine C L hL) (La' := arithmeticLambdaLine C L hL)
    (Lb := arithmeticLambdaLineOfModel C M) (Lb' := arithmeticLambdaLineOfModel C P)
    (Lab := arithmeticLambdaLineOfModel C B) (Lab' := arithmeticLambdaLineOfModel C D)
    (LO := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (LO' := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (LbE := arithmeticLambdaLineOfModel C T) (LbE' := arithmeticLambdaLineOfModel C U)
    (LabE := arithmeticLambdaLineOfModel C V) (LabE' := arithmeticLambdaLineOfModel C W)
    (Nb := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice)
    (Nab := (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (sheafTensor L N) (hN := sheafTensor_locallyRankOne L N hL hN)).lattice)
    (LinearEquiv.refl (𝓞 K) _) (arithmeticLambdaModelComparison C M P) (arithmeticLambdaModelComparison C B D)
    (LinearEquiv.refl (𝓞 K) _) (arithmeticLambdaModelComparison C T U) (arithmeticLambdaModelComparison C V W)
    (arithmeticInsertionOnModels C E N hN M T).symm
    (arithmeticBalancedInsertionOnModels C E L N hL hN B Q V).symm
    (arithmeticInsertionOnModels C E N hN P U).symm
    (arithmeticBalancedInsertionOnModels C E L N hL hN D S W).symm F

theorem arithmeticNegativeCubeModelHead_natural (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCubeModelHeadSquare C E L N hL hN M P T U B D Q S V W := by
  unfold arithmeticNegativeCubeModelHeadSquare
  intro F
  exact actualCubeHeadModelProof C E L N hL hN M P T U B D Q S V W F

end ArithCoh.Deligne
