import RequestProject.Deligne.ArithmeticNegativeCubeModelHead
/-! Deligne7.4 original negative cube in determinant-Hom presentation.
The arrow consumes the actual five-model original head,SAME native determinant
tensor norm and canonical original negative-pairing factor. Its WHOLE model
square is proved on EVERY actual vector from produced head coherence;no cube,
contraction,comparison or metric endpoint is supplied. Canonical pointwise
Hom module aliases are definitionally the EXISTING native actions.
Original CrossEffect/graded/iteration/cover/base-change descent,Ic2/9.9,
independent Mumford12,derivedRΓ/Serre/SAME-map metrics remain OPEN. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne
section AssemblyInterior
variable {R : Type*} [CommRing R]
attribute [local instance] free_of_flat_of_isLocalRing
private theorem assemblyLineRank (P : Type*) [AddCommGroup P] [Module R P]
    [Module.Invertible R P] : HasRank (R := R) P 1 := by
  intro p
  rw [rankAtStalk_eq_finrank_tensorProduct]
  exact Module.Invertible.finrank_eq_one _ _
private def assemblyHomTensor (A B C D : Type*)
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup B] [Module R B] [Module.Invertible R B]
    [AddCommGroup C] [Module R C] [Module.Invertible R C]
    [AddCommGroup D] [Module R D] [Module.Invertible R D] :
    (A →ₗ[R] C) ⊗[R] (B →ₗ[R] D) ≃ₗ[R] (A ⊗[R] B →ₗ[R] C ⊗[R] D) :=
  homTensorLine (assemblyLineRank C) (assemblyLineRank A) (assemblyLineRank D) (assemblyLineRank B)
private def assemblyHomCancel (P A B : Type*) [AddCommGroup P] [Module R P]
    [Module.Invertible R P] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] :
    (A →ₗ[R] B) ≃ₗ[R] (P ⊗[R] A →ₗ[R] P ⊗[R] B) :=
  (Module.Invertible.rTensorEquiv A B
    ((TensorProduct.comm R P (Module.Dual R P)).trans (Module.Invertible.linearEquiv R P))).trans
    (LinearEquiv.arrowCongr (TensorProduct.comm R A P) (TensorProduct.comm R B P))
private def assemblyNativeSwap {Na Nb Nc No : Type*}
    [AddCommGroup Na] [Module R Na] [AddCommGroup Nb] [Module R Nb]
    [AddCommGroup Nc] [Module R Nc] [AddCommGroup No] [Module R No]
    [Module.Invertible R Nb] [Module.Invertible R No]
    (m : Nc ⊗[R] No ≃ₗ[R] Na ⊗[R] Nb) :
    (Nb →ₗ[R] Nc) ≃ₗ[R] (No →ₗ[R] Na) :=
  (assemblyHomCancel No Nb Nc).trans
    ((LinearEquiv.arrowCongr (TensorProduct.comm R No Nb) (TensorProduct.comm R No Nc)).trans
      ((LinearEquiv.arrowCongr (LinearEquiv.refl R _) (m.trans (TensorProduct.comm R Na Nb))).trans
        (assemblyHomCancel Nb No Na).symm))
private def assemblyEnd (P : Type*) [AddCommGroup P] [Module R P] [Module.Invertible R P] :
    (P →ₗ[R] P) ≃ₗ[R] R :=
  (homInvEquiv P P).trans ((TensorProduct.comm R P (Module.Dual R P)).trans
    (Module.Invertible.linearEquiv R P))
private def assemblyHomContraction (A O : Type*)
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup O] [Module R O] [Module.Invertible R O] :
    (O →ₗ[R] A) ⊗[R] (A →ₗ[R] O) ≃ₗ[R] R :=
  (assemblyHomTensor O A A O).trans
    ((LinearEquiv.arrowCongr (LinearEquiv.refl R _)
      (TensorProduct.comm R A O)).trans (assemblyEnd (O ⊗[R] A)))
end AssemblyInterior
section AssemblyNegative
variable {R Pm Pp Pm' Pp' T Q : Type*} [CommRing R]
 [AddCommMonoid Pm] [Module R Pm] [AddCommMonoid Pp] [Module R Pp]
 [AddCommMonoid Pm'] [Module R Pm'] [AddCommMonoid Pp'] [Module R Pp']
 [AddCommMonoid T] [Module R T] [AddCommMonoid Q] [Module R Q]
private def assemblyNegative (u : Pp ≃ₗ[R] Pm ⊗[R] T) (c : T ⊗[R] Q ≃ₗ[R] R) :=
  (TensorProduct.rid R Pm).symm.trans
    ((TensorProduct.congr (LinearEquiv.refl R Pm) c.symm).trans
      ((TensorProduct.assoc R Pm T Q).symm.trans
        (TensorProduct.congr u.symm (LinearEquiv.refl R Q))))
private theorem assemblyNegative_square (u : Pp ≃ₗ[R] Pm ⊗[R] T)
    (c : T ⊗[R] Q ≃ₗ[R] R) (x : Pm) :
    TensorProduct.congr u (LinearEquiv.refl R Q) (assemblyNegative u c x) =
      (TensorProduct.assoc R Pm T Q).symm (x ⊗ₜ[R] c.symm 1) := by
  let e := TensorProduct.congr u.symm (LinearEquiv.refl R Q)
  change e.symm (e _) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private def assemblyNegativeStatement (a : Pm ≃ₗ[R] Pm') (b : Pp ≃ₗ[R] Pp')
    (u : Pp ≃ₗ[R] Pm ⊗[R] T) (u' : Pp' ≃ₗ[R] Pm' ⊗[R] T)
    (c : T ⊗[R] Q ≃ₗ[R] R)
    (x : Pm) : Prop :=
    assemblyNegative u' c (a x) = TensorProduct.congr b (LinearEquiv.refl R Q) (assemblyNegative u c x)

private theorem assemblyNegative_natural (a : Pm ≃ₗ[R] Pm') (b : Pp ≃ₗ[R] Pp')
    (u : Pp ≃ₗ[R] Pm ⊗[R] T) (u' : Pp' ≃ₗ[R] Pm' ⊗[R] T)
    (c : T ⊗[R] Q ≃ₗ[R] R)
    (h : ∀ y, u' (b y) = TensorProduct.congr a (LinearEquiv.refl R T) (u y)) (x : Pm) :
    assemblyNegative u' c (a x) = TensorProduct.congr b (LinearEquiv.refl R Q) (assemblyNegative u c x) := by
  apply (TensorProduct.congr u' (LinearEquiv.refl R Q)).injective
  have ht (z : Pp ⊗[R] Q) :
      TensorProduct.congr u' (LinearEquiv.refl R Q)
        (TensorProduct.congr b (LinearEquiv.refl R Q) z) =
      TensorProduct.congr (TensorProduct.congr a (LinearEquiv.refl R T)) (LinearEquiv.refl R Q)
        (TensorProduct.congr u (LinearEquiv.refl R Q) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul y q => simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, h]
  rw [assemblyNegative_square, ht, assemblyNegative_square]
  generalize c.symm 1 = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
  | tmul t q => rfl


private theorem assemblyNegative_natural_closed (a : Pm ≃ₗ[R] Pm') (b : Pp ≃ₗ[R] Pp')
    (u : Pp ≃ₗ[R] Pm ⊗[R] T) (u' : Pp' ≃ₗ[R] Pm' ⊗[R] T)
    (c : T ⊗[R] Q ≃ₗ[R] R)
    (h : ∀ y, u' (b y) = TensorProduct.congr a (LinearEquiv.refl R T) (u y)) (x : Pm) :
    assemblyNegativeStatement a b u u' c x :=
  assemblyNegative_natural a b u u' c h x

end AssemblyNegative
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
private theorem assemblyUnitInvertible {R F : Type*} [CommRing R] [Field F]
    [Algebra R F] [FaithfulSMul R F] (I : (Submodule R F)ˣ) : Module.Invertible R I :=
  Module.Invertible.left (Submodule.tensorInvEquiv I)
private abbrev assemblySupportLine (N : C.X.Modules) (hN : LocallyRankOne N) :=
  (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice
private def assemblySupportInvertible (N : C.X.Modules) (hN : LocallyRankOne N) :=
  assemblyUnitInvertible (R := 𝓞 K) (F := K) (assemblySupportLine C E N hN)
private def assemblyActualNativeSwap (L N : C.X.Modules)
    (hL : LocallyRankOne L) (hN : LocallyRankOne N) :=
  letI := assemblySupportInvertible C E N hN
  letI := assemblySupportInvertible C E (SheafOfModules.unit C.X.ringCatSheaf)
    (locallyRankOne_unit C.X)
  assemblyNativeSwap (R := 𝓞 K)
    (Na := assemblySupportLine C E L hL)
    (Nb := assemblySupportLine C E N hN)
    (Nc := assemblySupportLine C E (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN))
    (No := assemblySupportLine C E (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (arithmeticCartierNativeDeterminantTensorEquiv C E L N hL hN)
private def assemblyActualEvaluation (L : C.X.Modules) (hL : LocallyRankOne L) :=
  letI := assemblySupportInvertible C E L hL
  letI := assemblySupportInvertible C E (SheafOfModules.unit C.X.ringCatSheaf)
    (locallyRankOne_unit C.X)
  assemblyHomContraction (R := 𝓞 K)
    (assemblySupportLine C E L hL)
    (assemblySupportLine C E (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
def arithmeticNativeCubeHomContraction (L N : C.X.Modules)
    (hL : LocallyRankOne L) (hN : LocallyRankOne N) :=
  (TensorProduct.congr (assemblyActualNativeSwap C E L N hL hN)
    (arithmeticPairingNegativeHomNorm C E L hL)).trans (assemblyActualEvaluation C E L hL)
private def assemblyNativeHomModule {R A B : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] :
    Module R (A →ₗ[R] B) := inferInstance
private def assemblyActualHomModule (L : C.X.Modules) (hL : LocallyRankOne L)
    {X Y : C.X.Modules} (M : arithmeticLineModel C X) (B : arithmeticLineModel C Y) :=
  assemblyNativeHomModule (R := 𝓞 K)
    (A := arithmeticLambdaLine C L hL ⊗[𝓞 K] arithmeticLambdaLineOfModel C M)
    (B := arithmeticLambdaLineOfModel C B ⊗[𝓞 K]
      arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
private def assemblyActualNormHomModule (L N : C.X.Modules)
    (hL : LocallyRankOne L) (hN : LocallyRankOne N) :=
  assemblyNativeHomModule (R := 𝓞 K)
    (A := assemblySupportLine C E N hN)
    (B := assemblySupportLine C E (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN))

def arithmeticNegativeHomCubeOfModels (L N : C.X.Modules)
    (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
  letI := assemblyActualHomModule C L hL M B
  letI := assemblyActualHomModule C L hL T V
  letI := assemblyActualNormHomModule C E L N hL hN
  assemblyNegative (R := 𝓞 K)
    (Pm := arithmeticLambdaLine C L hL ⊗[𝓞 K] arithmeticLambdaLineOfModel C M →ₗ[𝓞 K]
      arithmeticLambdaLineOfModel C B ⊗[𝓞 K]
        arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (Pp := arithmeticLambdaLine C L hL ⊗[𝓞 K] arithmeticLambdaLineOfModel C T →ₗ[𝓞 K]
      arithmeticLambdaLineOfModel C V ⊗[𝓞 K]
        arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (T := arithmeticNegativeCubeNormHom C E L N hL hN)
    (Q := arithmeticPairingLine C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) L
      (locallyRankOne_twistDownUnit E) hL)
    (arithmeticNegativeCubeModelHead C E L N hL hN M T B Q V)
    (arithmeticNativeCubeHomContraction C E L N hL hN)

private def actualCubeHomModelProof (L N : C.X.Modules)
    (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N))
    (x : arithmeticLambdaLine C L hL ⊗[𝓞 K] arithmeticLambdaLineOfModel C M →ₗ[𝓞 K]
      arithmeticLambdaLineOfModel C B ⊗[𝓞 K]
        arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)) :=
  letI := assemblyActualHomModule C L hL M B
  letI := assemblyActualHomModule C L hL P D
  letI := assemblyActualHomModule C L hL T V
  letI := assemblyActualHomModule C L hL U W
  letI := assemblyActualNormHomModule C E L N hL hN
  assemblyNegative_natural_closed (R := 𝓞 K)
    (a := arithmeticNegativeCubeHomChange C L hL M P B D)
    (b := arithmeticNegativeCubeHomChange C L hL T U V W)
    (u := arithmeticNegativeCubeModelHead C E L N hL hN M T B Q V)
    (u' := arithmeticNegativeCubeModelHead C E L N hL hN P U D S W)
    (c := arithmeticNativeCubeHomContraction C E L N hL hN)
    (arithmeticNegativeCubeModelHead_natural C E L N hL hN M P T U B D Q S V W) x
def arithmeticNegativeHomCubeModelSquare (L N : C.X.Modules)
    (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) : Prop :=
  ∀ (x :arithmeticLambdaLine C L hL ⊗[𝓞 K] arithmeticLambdaLineOfModel C M →ₗ[𝓞 K]
      arithmeticLambdaLineOfModel C B ⊗[𝓞 K]
        arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)),
  letI := assemblyActualHomModule C L hL M B
  letI := assemblyActualHomModule C L hL P D
  letI := assemblyActualHomModule C L hL T V
  letI := assemblyActualHomModule C L hL U W
  letI := assemblyActualNormHomModule C E L N hL hN
  assemblyNegativeStatement (R := 𝓞 K)
    (a := arithmeticNegativeCubeHomChange C L hL M P B D)
    (b := arithmeticNegativeCubeHomChange C L hL T U V W)
    (u := arithmeticNegativeCubeModelHead C E L N hL hN M T B Q V)
    (u' := arithmeticNegativeCubeModelHead C E L N hL hN P U D S W)
    (c := arithmeticNativeCubeHomContraction C E L N hL hN)
    x

theorem arithmeticNegativeHomCubeOfModels_natural (L N : C.X.Modules)
    (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M P : arithmeticLineModel C (twistDown E.ι N)) (T U : arithmeticLineModel C N)
    (B D : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q S : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V W : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeHomCubeModelSquare C E L N hL hN M P T U B D Q S V W := by
  unfold arithmeticNegativeHomCubeModelSquare
  intro x
  exact actualCubeHomModelProof C E L N hL hN M P T U B D Q S V W x

end ArithCoh.Deligne
