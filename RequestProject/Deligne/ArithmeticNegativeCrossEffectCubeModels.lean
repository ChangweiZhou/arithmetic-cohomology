import RequestProject.Deligne.ArithmeticNegativeHomCubeModels
/-! Deligne §7.4: original arithmetic negative cube on its genuine CrossEffect
carriers, using the SAME published native Hom cube and canonical negative factor.
Both intermediate pointwise Hom actions are PROVED identical by scalar-function
rfl. Only codomain dictionaries of canonical homInvEquiv identifications are
normalized; their EVERY-vector forward/inverse functions are unchanged. Exact
helper dictionaries are taken from the actual maps, with fail-closed equality
guards. No supplied cube,compatibility,metric,RR or Module-equality premise.
The whole native-Hom square is proved on EVERY actual CrossEffect vector.
This is the actual carrier/normalization attachment; full cube model/graded/
iteration/cover/base-change descent,Ic2/9.8/9.9,independent Mumford12,derivedRΓ,
normalized Serre and SAME-map metrics remain OPEN. Full paper §§1–11 ACTIVE.
-/
set_option autoImplicit false
noncomputable section
open Module ArithCoh.Deligne
open scoped TensorProduct
namespace DeligneHomInversePure
variable {R A B : Type*} [CommRing R]
 [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
 [Module.Invertible R B]
attribute [local instance] free_of_flat_of_isLocalRing
private theorem lineRank : HasRank (R := R) B 1 := by
  intro p
  rw [rankAtStalk_eq_finrank_tensorProduct]
  exact Module.Invertible.finrank_eq_one _ _
private theorem inverse_pure (a : A) (f : Module.Dual R B) :
    (ArithCoh.Deligne.homInvEquiv B A).symm (a ⊗ₜ[R] f) = f.smulRight a := by
  let e1 := Module.Invertible.rTensorEquiv B A (Module.Invertible.linearEquiv R B)
  let ev := (TensorProduct.comm R B (Module.Dual R B)).trans (Module.Invertible.linearEquiv R B)
  let e2 := LinearEquiv.congrLeft (A ⊗[R] Module.Dual R B) R ev
  let e3 := LinearMap.ringLmapEquivSelf R R (A ⊗[R] Module.Dual R B)
  apply e1.injective
  change e1 (e1.symm ((e2.trans e3).symm (a ⊗ₜ[R] f))) = e1 (f.smulRight a)
  rw [LinearEquiv.apply_symm_apply]
  apply TensorProduct.ext'
  intro b g
  change (g b) • (a ⊗ₜ[R] f) = (f b • a) ⊗ₜ[R] g
  have h := congrArg (fun φ : Module.Dual R B => a ⊗ₜ[R] φ)
    (smul_dual_comm_of_rank_one (lineRank (R := R) (B := B)) g f b)
  simpa only [TensorProduct.tmul_smul, TensorProduct.smul_tmul'] using h

section Natural
variable {A' B' : Type*} [AddCommGroup A'] [Module R A']
  [AddCommGroup B'] [Module R B'] [Module.Invertible R B']
private theorem inverse_natural (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (z : A ⊗[R] Module.Dual R B) :
    (homInvEquiv B' A').symm (TensorProduct.congr a b.symm.dualMap z) =
      LinearEquiv.arrowCongr b a ((homInvEquiv B A).symm z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul x f =>
    rw [TensorProduct.congr_tmul, inverse_pure, inverse_pure]
    apply LinearMap.ext
    intro y
    simp only [LinearMap.smulRight_apply, LinearEquiv.dualMap_apply,
      LinearEquiv.arrowCongr_apply, map_smul]
end Natural
end DeligneHomInversePure

namespace DelignePairingHomNaturality
open ArithCoh.Deligne ArithCoh.DRR.PairingMaps
variable {R : Type*} [CommRing R]
attribute [local instance] free_of_flat_of_isLocalRing
private theorem rankOne (P : Type*) [AddCommGroup P] [Module R P]
    [Module.Invertible R P] : HasRank (R := R) P 1 := by
  intro p
  rw [rankAtStalk_eq_finrank_tensorProduct]
  exact Module.Invertible.finrank_eq_one _ _
private def homTensor (A B C D : Type*)
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup B] [Module R B] [Module.Invertible R B]
    [AddCommGroup C] [Module R C] [Module.Invertible R C]
    [AddCommGroup D] [Module R D] [Module.Invertible R D] :=
  homTensorLine (rankOne (R := R) C) (rankOne (R := R) A)
    (rankOne (R := R) D) (rankOne (R := R) B)
private def pairingHom (A B D O : Type*)
    [AddCommGroup A] [Module R A] [Module.Invertible R A]
    [AddCommGroup B] [Module R B] [Module.Invertible R B]
    [AddCommGroup D] [Module R D] [Module.Invertible R D]
    [AddCommGroup O] [Module R O] [Module.Invertible R O] :
    CrossEffectLine R A B D O ≃ₗ[R] (D ⊗[R] B →ₗ[R] A ⊗[R] O) :=
  (TensorProduct.congr (homInvEquiv B A).symm
    ((TensorProduct.comm R (Module.Dual R D) O).trans (homInvEquiv D O).symm)).trans
    ((homTensor B D A O).trans
      (LinearEquiv.arrowCongr (TensorProduct.comm R B D) (LinearEquiv.refl R _)))
variable {A B D O : Type*}
 [AddCommGroup A] [Module R A] [Module.Invertible R A]
 [AddCommGroup B] [Module R B] [Module.Invertible R B]
 [AddCommGroup D] [Module R D] [Module.Invertible R D]
 [AddCommGroup O] [Module R O] [Module.Invertible R O]
private theorem pairingHom_pure (a : A) (f : Module.Dual R B) (g : Module.Dual R D)
    (o : O) (d : D) (b : B) :
    pairingHom A B D O ((a ⊗ₜ[R] f) ⊗ₜ[R] (g ⊗ₜ[R] o)) (d ⊗ₜ[R] b) =
      (f b • a) ⊗ₜ[R] (g d • o) := by
  simp only [pairingHom, homTensor, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.comm_tmul, DeligneHomInversePure.inverse_pure, homTensorLine_tmul,
    LinearEquiv.arrowCongr_apply, TensorProduct.comm_symm, TensorProduct.comm_tmul,
    TensorProduct.map_tmul, LinearMap.smulRight_apply, LinearEquiv.refl_apply]
variable {A' B' D' O' : Type*}
 [AddCommGroup A'] [Module R A'] [Module.Invertible R A']
 [AddCommGroup B'] [Module R B'] [Module.Invertible R B']
 [AddCommGroup D'] [Module R D'] [Module.Invertible R D']
 [AddCommGroup O'] [Module R O'] [Module.Invertible R O']
private theorem pairingHom_natural (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B')
    (d : D ≃ₗ[R] D') (o : O ≃ₗ[R] O') :
    (TensorProduct.congr (TensorProduct.congr a b.symm.dualMap)
      (TensorProduct.congr d.symm.dualMap o)).trans (pairingHom A' B' D' O') =
      (pairingHom A B D O).trans
        (LinearEquiv.arrowCongr (TensorProduct.congr d b) (TensorProduct.congr a o)) := by
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext' fun z w => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [TensorProduct.add_tmul, map_add, hz, hz']
  | tmul x f =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
    | tmul g y =>
      apply TensorProduct.ext'
      intro dd bb
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, pairingHom_pure, LinearEquiv.arrowCongr_apply,
        TensorProduct.congr_symm_tmul, LinearEquiv.dualMap_apply, map_smul]
end DelignePairingHomNaturality


namespace DelignePairingHomNative
variable {R : Type*} [CommRing R]
private def pairingHom (A B D O : Type*)
 [AddCommMonoid A] [Module R A] [Module.Invertible R A]
 [AddCommMonoid B] [Module R B] [Module.Invertible R B]
 [AddCommMonoid D] [Module R D] [Module.Invertible R D]
 [AddCommMonoid O] [Module R O] [Module.Invertible R O] :
 ((A ⊗[R] Module.Dual R B) ⊗[R] (Module.Dual R D ⊗[R] O)) ≃ₗ[R]
   (D ⊗[R] B →ₗ[R] A ⊗[R] O) :=
 letI : AddCommGroup A := Module.addCommMonoidToAddCommGroup R
 letI : AddCommGroup B := Module.addCommMonoidToAddCommGroup R
 letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup R
 letI : AddCommGroup O := Module.addCommMonoidToAddCommGroup R
 DelignePairingHomNaturality.pairingHom (R := R) A B D O
variable {A B D O A' B' D' O' : Type*}
 [AddCommMonoid A] [Module R A] [Module.Invertible R A]
 [AddCommMonoid B] [Module R B] [Module.Invertible R B]
 [AddCommMonoid D] [Module R D] [Module.Invertible R D]
 [AddCommMonoid O] [Module R O] [Module.Invertible R O]
 [AddCommMonoid A'] [Module R A'] [Module.Invertible R A']
 [AddCommMonoid B'] [Module R B'] [Module.Invertible R B']
 [AddCommMonoid D'] [Module R D'] [Module.Invertible R D']
 [AddCommMonoid O'] [Module R O'] [Module.Invertible R O']
private def natural (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (d : D ≃ₗ[R] D') (o : O ≃ₗ[R] O') :
    (TensorProduct.congr (TensorProduct.congr a b.symm.dualMap)
      (TensorProduct.congr d.symm.dualMap o)).trans (pairingHom A' B' D' O') =
      (pairingHom A B D O).trans
        (LinearEquiv.arrowCongr (TensorProduct.congr d b) (TensorProduct.congr a o)) :=
 letI : AddCommGroup A := Module.addCommMonoidToAddCommGroup R
 letI : AddCommGroup B := Module.addCommMonoidToAddCommGroup R
 letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup R
 letI : AddCommGroup O := Module.addCommMonoidToAddCommGroup R
 letI : AddCommGroup A' := Module.addCommMonoidToAddCommGroup R
 letI : AddCommGroup B' := Module.addCommMonoidToAddCommGroup R
 letI : AddCommGroup D' := Module.addCommMonoidToAddCommGroup R
 letI : AddCommGroup O' := Module.addCommMonoidToAddCommGroup R
 DelignePairingHomNaturality.pairingHom_natural a b d o
private theorem pure (a : A) (f : Module.Dual R B) (g : Module.Dual R D)
    (o : O) (d : D) (b : B) :
    pairingHom A B D O ((a ⊗ₜ[R] f) ⊗ₜ[R] (g ⊗ₜ[R] o)) (d ⊗ₜ[R] b) =
      (f b • a) ⊗ₜ[R] (g d • o) := by
  letI : AddCommGroup A := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup B := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup O := Module.addCommMonoidToAddCommGroup R
  exact DelignePairingHomNaturality.pairingHom_pure a f g o d b
end DelignePairingHomNative

namespace DelignePairingCarrierChange
variable {R A B D O A' B' D' O' : Type*} [CommRing R]
 [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
 [AddCommMonoid D] [Module R D] [AddCommMonoid O] [Module R O]
 [AddCommMonoid A'] [Module R A'] [AddCommMonoid B'] [Module R B']
 [AddCommMonoid D'] [Module R D'] [AddCommMonoid O'] [Module R O']
private def change (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B')
 (d : D ≃ₗ[R] D') (o : O ≃ₗ[R] O') :=
 TensorProduct.congr (TensorProduct.congr a b.symm.dualMap)
   (TensorProduct.congr d.symm.dualMap o)
end DelignePairingCarrierChange
namespace DeligneCrossEffectCubeTransport
variable {R P P' A A' H H' J J' Q : Type*} [CommRing R]
 [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module R P']
 [AddCommMonoid A] [Module R A] [AddCommMonoid A'] [Module R A']
 [AddCommMonoid H] [Module R H] [AddCommMonoid H'] [Module R H']
 [AddCommMonoid J] [Module R J] [AddCommMonoid J'] [Module R J']
 [AddCommMonoid Q] [Module R Q]
private def transport (e : P ≃ₗ[R] H) (f : A ≃ₗ[R] J) (u : H ≃ₗ[R] J ⊗[R] Q) :=
 e.trans (u.trans (TensorProduct.congr f.symm (LinearEquiv.refl R Q)))
private theorem natural (e : P ≃ₗ[R] H) (e' : P' ≃ₗ[R] H')
 (f : A ≃ₗ[R] J) (f' : A' ≃ₗ[R] J')
 (u : H ≃ₗ[R] J ⊗[R] Q) (u' : H' ≃ₗ[R] J' ⊗[R] Q)
 (a : P ≃ₗ[R] P') (b : A ≃ₗ[R] A')
 (h : H ≃ₗ[R] H') (j : J ≃ₗ[R] J')
 (he : ∀ x, e' (a x) = h (e x))
 (hf : ∀ x, f' (b x) = j (f x))
 (hu : ∀ x, u' (h x) = TensorProduct.congr j (LinearEquiv.refl R Q) (u x))
 (x : P) :
 transport e' f' u' (a x) =
 TensorProduct.congr b (LinearEquiv.refl R Q) (transport e f u x) := by
 apply (TensorProduct.congr f' (LinearEquiv.refl R Q)).injective
 have cancel (z : J' ⊗[R] Q) :
     TensorProduct.congr f' (LinearEquiv.refl R Q)
       (TensorProduct.congr f'.symm (LinearEquiv.refl R Q) z) = z := by
   induction z using TensorProduct.induction_on with
   | zero => simp
   | add z w hz hw => simp only [map_add, hz, hw]
   | tmul y q => simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
       LinearEquiv.apply_symm_apply]
 have right (z : J ⊗[R] Q) :
     TensorProduct.congr f' (LinearEquiv.refl R Q)
       (TensorProduct.congr b (LinearEquiv.refl R Q)
         (TensorProduct.congr f.symm (LinearEquiv.refl R Q) z)) =
       TensorProduct.congr j (LinearEquiv.refl R Q) z := by
   induction z using TensorProduct.induction_on with
   | zero => simp
   | add z w hz hw => simp only [map_add, hz, hw]
   | tmul y q => simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
       hf, LinearEquiv.apply_symm_apply]
 simp only [transport, LinearEquiv.trans_apply]
 rw [cancel, right, he, hu]
private def fromHom (u : H ≃ₗ[R] J ⊗[R] Q) (e : P ≃ₗ[R] H) (f : A ≃ₗ[R] J) :=
 transport e f u
private theorem square (u : H ≃ₗ[R] J ⊗[R] Q) (e : P ≃ₗ[R] H) (f : A ≃ₗ[R] J) (x : P) :
    TensorProduct.congr f (LinearEquiv.refl R Q) (fromHom u e f x) = u (e x) := by
  change TensorProduct.congr f (LinearEquiv.refl R Q)
    (TensorProduct.congr f.symm (LinearEquiv.refl R Q) (u (e x))) = _
  generalize u (e x) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul y q => simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearEquiv.apply_symm_apply]
end DeligneCrossEffectCubeTransport

namespace DeligneNativeCodomainModule
variable {R P H : Type*} [CommRing R]
 [AddCommMonoid P] [Module R P] [AddCommMonoid H]
private def normalize (m n : Module R H) (h : m = n)
    (e : letI := m; P ≃ₗ[R] H) : letI := n; P ≃ₗ[R] H := by
  cases h
  exact e
private theorem normalize_apply (m n : Module R H) (h : m = n)
    (e : letI := m; P ≃ₗ[R] H) (x : P) : normalize m n h e x = e x := by
  cases h
  rfl
private theorem normalize_symm_apply (m n : Module R H) (h : m = n)
    (e : letI := m; P ≃ₗ[R] H) (x : H) : (normalize m n h e).symm x = e.symm x := by
  cases h
  rfl
end DeligneNativeCodomainModule

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.PairingMaps
namespace ArithCoh.Deligne
attribute [local irreducible] integralDeterminantData commonCechFiniteModel
variable {K : Type} [Field K] [NumberField K]
 (C : LCIProjectiveFlatRelativeCurve K)
private theorem carrierLambdaInvertible {R F : Type*} [CommRing R] [Field F]
    [Algebra R F] [FaithfulSMul R F] (I J : (Submodule R F)ˣ) :
    Module.Invertible R (LambdaLine I J) := by
  letI : Module.Invertible R (I * J⁻¹ : (Submodule R F)ˣ) :=
    Module.Invertible.left (Submodule.tensorInvEquiv (I * J⁻¹))
  exact Module.Invertible.congr (lambdaLatticeEquiv I J).symm
private def carrierModelInvertible {N : C.X.Modules} (M : arithmeticLineModel C N) :=
  carrierLambdaInvertible (R := 𝓞 K) (F := K)
    (integralDeterminantData (𝓞 K) K M.P0).lattice
    (integralDeterminantData (𝓞 K) K M.P1).lattice
private def carrierCommonInvertible (N : C.X.Modules) (hN : LocallyRankOne N) :=
  carrierModelInvertible C (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN)
private def arithmeticPairingModelsToHom (L : C.X.Modules) (hL : LocallyRankOne L)
    {N Q : C.X.Modules} (M : arithmeticLineModel C N) (T : arithmeticLineModel C Q) :=
  letI := carrierCommonInvertible C L hL
  letI := carrierCommonInvertible C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)
  letI := carrierModelInvertible C M
  letI := carrierModelInvertible C T
  DelignePairingHomNative.pairingHom (R := 𝓞 K)
    (arithmeticLambdaLineOfModel C T) (arithmeticLambdaLineOfModel C M)
    (arithmeticLambdaLine C L hL)
    (arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))

private def arithmeticPairingModelsChange (L : C.X.Modules) (hL : LocallyRankOne L)
    {N Q : C.X.Modules} (M P : arithmeticLineModel C N) (T U : arithmeticLineModel C Q) :=
  DelignePairingCarrierChange.change (R := 𝓞 K)
    (arithmeticLambdaModelComparison C T U) (arithmeticLambdaModelComparison C M P)
    (LinearEquiv.refl (𝓞 K) (arithmeticLambdaLine C L hL))
    (LinearEquiv.refl (𝓞 K)
      (arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)))
private def actualPairingModelsToHomNaturality (L : C.X.Modules) (hL : LocallyRankOne L)
    {N Q : C.X.Modules} (M P : arithmeticLineModel C N) (T U : arithmeticLineModel C Q) :=
  letI := carrierCommonInvertible C L hL
  letI := carrierCommonInvertible C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)
  letI := carrierModelInvertible C M
  letI := carrierModelInvertible C P
  letI := carrierModelInvertible C T
  letI := carrierModelInvertible C U
  DelignePairingHomNative.natural (R := 𝓞 K)
    (A := arithmeticLambdaLineOfModel C T) (A' := arithmeticLambdaLineOfModel C U)
    (B := arithmeticLambdaLineOfModel C M) (B' := arithmeticLambdaLineOfModel C P)
    (D := arithmeticLambdaLine C L hL) (D' := arithmeticLambdaLine C L hL)
    (O := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (O' := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (arithmeticLambdaModelComparison C T U) (arithmeticLambdaModelComparison C M P)
    (LinearEquiv.refl (𝓞 K) (arithmeticLambdaLine C L hL))
    (LinearEquiv.refl (𝓞 K)
      (arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)))

private def originalHomCubePointwise (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) := by
  let u := arithmeticNegativeHomCubeOfModels C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let names ← ["_private.RequestProject.Deligne.ArithmeticNegativeHomCubeModels.0.ArithCoh.Deligne.assemblyActualHomModule",
        "_private.RequestProject.Deligne.ArithmeticNegativeHomCubeModels.0.ArithCoh.Deligne.assemblyNativeHomModule"].toArray.mapM fun target => do
        let some n := (← Lean.getEnv).constants.toList.findSome? (fun (n, _) =>
          if n.toString == target then some n else none)
          | throwError "missing EXACT existing canonical Module alias {target}"
        pure (Lean.mkIdent n)
      let ctx ← Lean.getLCtx
      let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == `u then some d else none)
        | throwError "missing original cube local"
      let uv := Lean.mkIdent d.userName
      Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [inferInstance, $[$names:ident],*] at $uv:ident)))
  exact u

private def actualCubeSourceModuleEquality (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) := by
  let e := arithmeticPairingModelsToHom C L hL M B
  let u := originalHomCubePointwise C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let some ed := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == `e then some d else none)
        | throwError "no actual pairing map"
      let some ud := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == `u then some d else none)
        | throwError "no original actual cube"
      let et ← Lean.Meta.whnf ed.type
      let ut ← Lean.Meta.whnf ud.type
      let ty ← Lean.Meta.mkEq et.getAppArgs[13]! ut.getAppArgs[12]!
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) ty) do
        throwError "cannot assign inferred native equality type"
      let sub ← Lean.Meta.mkFreshExprMVar ty
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [sub.mvarId!]
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Module.ext'; intro r f; apply LinearMap.ext; intro z; rfl))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do throwError "scalar equality open"
      Lean.Elab.Tactic.setGoals goals
      Lean.Elab.Tactic.closeMainGoal `same_native_action (← Lean.instantiateMVars sub))
private def actualCubeTargetModuleEquality (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) := by
  let e := arithmeticPairingModelsToHom C L hL T V
  let u := originalHomCubePointwise C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let some ed := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == `e then some d else none)
        | throwError "no actual pairing map"
      let some ud := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == `u then some d else none)
        | throwError "no original actual cube"
      let et ← Lean.Meta.whnf ed.type
      let ut ← Lean.Meta.whnf ud.type
      let ty ← Lean.Meta.mkEq et.getAppArgs[13]! ut.getAppArgs[9]!.getAppArgs[6]!
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) ty) do
        throwError "cannot assign inferred native equality type"
      let sub ← Lean.Meta.mkFreshExprMVar ty
      let goals ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [sub.mvarId!]
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Module.ext'; intro r f; apply LinearMap.ext; intro z; rfl))
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do throwError "scalar equality open"
      Lean.Elab.Tactic.setGoals goals
      Lean.Elab.Tactic.closeMainGoal `same_native_action (← Lean.instantiateMVars sub))
private def sourcePairingAtCube (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
  DeligneNativeCodomainModule.normalize (R := 𝓞 K) _ _
    (actualCubeSourceModuleEquality C E L N hL hN M T B Q V)
    (arithmeticPairingModelsToHom C L hL M B)
private def targetPairingAtCube (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
  DeligneNativeCodomainModule.normalize (R := 𝓞 K) _ _
    (actualCubeTargetModuleEquality C E L N hL hN M T B Q V)
    (arithmeticPairingModelsToHom C L hL T V)

def arithmeticNegativeCrossEffectCubeOfModels (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
by
  let u := originalHomCubePointwise C E L N hL hN M T B Q V
  let e := sourcePairingAtCube C E L N hL hN M T B Q V
  let f := targetPairingAtCube C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing exact original map {n}"
        pure d
      let eu ← find `u
      let ee ← find `e
      let ef ← find `f
      let ut ← Lean.Meta.whnf eu.type
      let et ← Lean.Meta.whnf ee.type
      let ft ← Lean.Meta.whnf ef.type
      let ua := ut.getAppArgs
      let ea := et.getAppArgs
      let fa := ft.getAppArgs
      let ta := ua[9]!.getAppArgs
      unless ea[13]! == ua[12]! && fa[13]! == ta[6]! do
        throwError "original cube dictionaries are not exact"
      let ring ← Lean.Meta.synthInstance (← Lean.Meta.mkAppM ``CommRing #[ua[0]!])
      let args := #[ua[0]!, ea[8]!, fa[8]!, ua[8]!, ta[2]!, ta[3]!, ring,
        ea[10]!,ea[12]!,fa[10]!,fa[12]!,ua[10]!,ua[12]!,ta[4]!,ta[6]!,ta[5]!,ta[7]!,
        Lean.mkFVar eu.fvarId,Lean.mkFVar ee.fvarId,Lean.mkFVar ef.fvarId]
      let app ← Lean.Meta.mkAppOptM ``DeligneCrossEffectCubeTransport.fromHom (args.map some)
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) (← Lean.Meta.inferType app)) do
        throwError "cannot infer exact canonical cube result"
      Lean.Elab.Tactic.closeMainGoal `actual_native_dictionary_application app)
private def actualCrossEffectCubeSquareProof (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
by
  let u := originalHomCubePointwise C E L N hL hN M T B Q V
  let e := sourcePairingAtCube C E L N hL hN M T B Q V
  let f := targetPairingAtCube C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing exact original map {n}"
        pure d
      let eu ← find `u
      let ee ← find `e
      let ef ← find `f
      let ut ← Lean.Meta.whnf eu.type
      let et ← Lean.Meta.whnf ee.type
      let ft ← Lean.Meta.whnf ef.type
      let ua := ut.getAppArgs
      let ea := et.getAppArgs
      let fa := ft.getAppArgs
      let ta := ua[9]!.getAppArgs
      unless ea[13]! == ua[12]! && fa[13]! == ta[6]! do
        throwError "original cube dictionaries are not exact"
      let ring ← Lean.Meta.synthInstance (← Lean.Meta.mkAppM ``CommRing #[ua[0]!])
      let args := #[ua[0]!, ea[8]!, fa[8]!, ua[8]!, ta[2]!, ta[3]!, ring,
        ea[10]!,ea[12]!,fa[10]!,fa[12]!,ua[10]!,ua[12]!,ta[4]!,ta[6]!,ta[5]!,ta[7]!,
        Lean.mkFVar eu.fvarId,Lean.mkFVar ee.fvarId,Lean.mkFVar ef.fvarId]
      let app ← Lean.Meta.mkAppOptM ``DeligneCrossEffectCubeTransport.square (args.map some)
      let original ← Lean.Elab.Tactic.getMainGoal
      unless (← Lean.Meta.isDefEq (← original.getType) (← Lean.Meta.inferType app)) do
        throwError "cannot infer exact canonical cube result"
      Lean.Elab.Tactic.closeMainGoal `actual_native_dictionary_application app)

private def actualSourcePairingProof (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
  DeligneNativeCodomainModule.normalize_apply (R := 𝓞 K) _ _
    (actualCubeSourceModuleEquality C E L N hL hN M T B Q V)
    (arithmeticPairingModelsToHom C L hL M B)

private def actualSourcePairingInverseProof (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
  DeligneNativeCodomainModule.normalize_symm_apply (R := 𝓞 K) _ _
    (actualCubeSourceModuleEquality C E L N hL hN M T B Q V)
    (arithmeticPairingModelsToHom C L hL M B)

private def actualTargetPairingProof (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
  DeligneNativeCodomainModule.normalize_apply (R := 𝓞 K) _ _
    (actualCubeTargetModuleEquality C E L N hL hN M T B Q V)
    (arithmeticPairingModelsToHom C L hL T V)

private def actualTargetPairingInverseProof (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
  DeligneNativeCodomainModule.normalize_symm_apply (R := 𝓞 K) _ _
    (actualCubeTargetModuleEquality C E L N hL hN M T B Q V)
    (arithmeticPairingModelsToHom C L hL T V)

def arithmeticNegativeCrossEffectCube_squareStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualCrossEffectCubeSquareProof C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing original parameter {n}"
        pure d
      let hd ← find `h
      let prop ← Lean.instantiateMVars hd.type
      let some part := prop.find? (fun e => e.isAppOf ``DeligneCrossEffectCubeTransport.fromHom)
        | throwError "missing exact original map constructor"
      let actualArgs ← #[`C, `E, `L, `N, `hL, `hN, `M, `T, `B, `Q, `V].mapM fun n => do
        pure (Lean.mkFVar (← find n).fvarId)
      let actual ← Lean.Meta.mkAppM ``arithmeticNegativeCrossEffectCubeOfModels actualArgs
      unless (← Lean.Meta.isDefEq part actual) do
        throwError "constructor does not definitionally equal SAME original map"
      let actualProp := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `original_actual_map_specification actualProp)

theorem arithmeticNegativeCrossEffectCube_square (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_squareStatement C E L N hL hN M T B Q V := by
  unfold arithmeticNegativeCrossEffectCube_squareStatement
  exact actualCrossEffectCubeSquareProof C E L N hL hN M T B Q V

def arithmeticNegativeCrossEffectCube_sourceStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualSourcePairingProof C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing original parameter {n}"
        pure d
      let hd ← find `h
      let prop ← Lean.instantiateMVars hd.type
      let some part := prop.find? (fun e => e.isAppOf ``DeligneNativeCodomainModule.normalize)
        | throwError "missing exact original map constructor"
      let actualArgs ← #[`C, `E, `L, `N, `hL, `hN, `M, `T, `B, `Q, `V].mapM fun n => do
        pure (Lean.mkFVar (← find n).fvarId)
      let actual ← Lean.Meta.mkAppM ``sourcePairingAtCube actualArgs
      unless (← Lean.Meta.isDefEq part actual) do
        throwError "constructor does not definitionally equal SAME original map"
      let actualProp := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `original_actual_map_specification actualProp)

theorem arithmeticNegativeCrossEffectCube_source (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_sourceStatement C E L N hL hN M T B Q V := by
  unfold arithmeticNegativeCrossEffectCube_sourceStatement
  exact actualSourcePairingProof C E L N hL hN M T B Q V

def arithmeticNegativeCrossEffectCube_sourceInverseStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualSourcePairingInverseProof C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing original parameter {n}"
        pure d
      let hd ← find `h
      let prop ← Lean.instantiateMVars hd.type
      let some part := prop.find? (fun e => e.isAppOf ``DeligneNativeCodomainModule.normalize)
        | throwError "missing exact original map constructor"
      let actualArgs ← #[`C, `E, `L, `N, `hL, `hN, `M, `T, `B, `Q, `V].mapM fun n => do
        pure (Lean.mkFVar (← find n).fvarId)
      let actual ← Lean.Meta.mkAppM ``sourcePairingAtCube actualArgs
      unless (← Lean.Meta.isDefEq part actual) do
        throwError "constructor does not definitionally equal SAME original map"
      let actualProp := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `original_actual_map_specification actualProp)

theorem arithmeticNegativeCrossEffectCube_sourceInverse (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_sourceInverseStatement C E L N hL hN M T B Q V := by
  unfold arithmeticNegativeCrossEffectCube_sourceInverseStatement
  exact actualSourcePairingInverseProof C E L N hL hN M T B Q V

def arithmeticNegativeCrossEffectCube_targetStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualTargetPairingProof C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing original parameter {n}"
        pure d
      let hd ← find `h
      let prop ← Lean.instantiateMVars hd.type
      let some part := prop.find? (fun e => e.isAppOf ``DeligneNativeCodomainModule.normalize)
        | throwError "missing exact original map constructor"
      let actualArgs ← #[`C, `E, `L, `N, `hL, `hN, `M, `T, `B, `Q, `V].mapM fun n => do
        pure (Lean.mkFVar (← find n).fvarId)
      let actual ← Lean.Meta.mkAppM ``targetPairingAtCube actualArgs
      unless (← Lean.Meta.isDefEq part actual) do
        throwError "constructor does not definitionally equal SAME original map"
      let actualProp := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `original_actual_map_specification actualProp)

theorem arithmeticNegativeCrossEffectCube_target (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_targetStatement C E L N hL hN M T B Q V := by
  unfold arithmeticNegativeCrossEffectCube_targetStatement
  exact actualTargetPairingProof C E L N hL hN M T B Q V

def arithmeticNegativeCrossEffectCube_targetInverseStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualTargetPairingInverseProof C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing original parameter {n}"
        pure d
      let hd ← find `h
      let prop ← Lean.instantiateMVars hd.type
      let some part := prop.find? (fun e => e.isAppOf ``DeligneNativeCodomainModule.normalize)
        | throwError "missing exact original map constructor"
      let actualArgs ← #[`C, `E, `L, `N, `hL, `hN, `M, `T, `B, `Q, `V].mapM fun n => do
        pure (Lean.mkFVar (← find n).fvarId)
      let actual ← Lean.Meta.mkAppM ``targetPairingAtCube actualArgs
      unless (← Lean.Meta.isDefEq part actual) do
        throwError "constructor does not definitionally equal SAME original map"
      let actualProp := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `original_actual_map_specification actualProp)

theorem arithmeticNegativeCrossEffectCube_targetInverse (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_targetInverseStatement C E L N hL hN M T B Q V := by
  unfold arithmeticNegativeCrossEffectCube_targetInverseStatement
  exact actualTargetPairingInverseProof C E L N hL hN M T B Q V

private def actualSourcePureProof (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :=
  letI := carrierCommonInvertible C L hL
  letI := carrierCommonInvertible C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)
  letI := carrierModelInvertible C M
  letI := carrierModelInvertible C B
  fun (a : arithmeticLambdaLineOfModel C B)
    (f : Module.Dual (𝓞 K) (arithmeticLambdaLineOfModel C M))
    (g : Module.Dual (𝓞 K) (arithmeticLambdaLine C L hL))
    (o : arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (d : arithmeticLambdaLine C L hL) (b : arithmeticLambdaLineOfModel C M) =>
  (congrArg (fun h => h (d ⊗ₜ[𝓞 K] b))
    (DeligneNativeCodomainModule.normalize_apply (R := 𝓞 K) _ _
      (actualCubeSourceModuleEquality C E L N hL hN M T B Q V)
      (arithmeticPairingModelsToHom C L hL M B)
      ((a ⊗ₜ[𝓞 K] f) ⊗ₜ[𝓞 K] (g ⊗ₜ[𝓞 K] o)))).trans
    (DelignePairingHomNative.pure (R := 𝓞 K) a f g o d b)

def arithmeticNegativeCrossEffectCube_sourcePureStatement (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) : Prop := by
  let h := actualSourcePureProof C E L N hL hN M T B Q V
  run_tac (show Lean.Elab.Tactic.TacticM Unit from do
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let find (n : Lean.Name) := do
        let some d := ctx.findDecl? (fun d => if d.userName.eraseMacroScopes == n then some d else none)
          | throwError "missing original parameter {n}"
        pure d
      let hd ← find `h
      let prop ← Lean.instantiateMVars hd.type
      let some part := prop.find? (fun e => e.isAppOf ``DeligneNativeCodomainModule.normalize)
        | throwError "missing exact original map constructor"
      let actualArgs ← #[`C, `E, `L, `N, `hL, `hN, `M, `T, `B, `Q, `V].mapM fun n => do
        pure (Lean.mkFVar (← find n).fvarId)
      let actual ← Lean.Meta.mkAppM ``sourcePairingAtCube actualArgs
      unless (← Lean.Meta.isDefEq part actual) do
        throwError "constructor does not definitionally equal SAME original map"
      let actualProp := prop.replace fun e => if e == part then some actual else none
      Lean.Elab.Tactic.closeMainGoal `original_actual_map_specification actualProp)

theorem arithmeticNegativeCrossEffectCube_sourcePure (E : RelEffCartierDivisor C.f)
    (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)
    (M : arithmeticLineModel C (twistDown E.ι N)) (T : arithmeticLineModel C N)
    (B : arithmeticLineModel C (sheafTensor L (twistDown E.ι N)))
    (Q : arithmeticLineModel C (twistDown E.ι (sheafTensor L N)))
    (V : arithmeticLineModel C (sheafTensor L N)) :
    arithmeticNegativeCrossEffectCube_sourcePureStatement C E L N hL hN M T B Q V := by
  unfold arithmeticNegativeCrossEffectCube_sourcePureStatement
  exact actualSourcePureProof C E L N hL hN M T B Q V

end ArithCoh.Deligne
