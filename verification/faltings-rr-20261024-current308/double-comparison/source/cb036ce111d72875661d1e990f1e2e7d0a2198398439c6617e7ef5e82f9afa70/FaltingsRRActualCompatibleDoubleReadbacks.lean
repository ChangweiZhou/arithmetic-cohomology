import FaltingsRRActualCompatibleDoubleBaseChange

/-! Readback of the same scalar cancellation on
kernel subtypes and full quotient representatives. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.DRR.ComplexComparison
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ]
  {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

 theorem originalDoubleCancel_natural (f : P →ₗ[R] Q)
    (x : complexTerm (R := R) (K := K) P) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ Q
      (complexDifferential (K := K) f x) =
    f.baseChange ℂ (TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul a x => simp only [complexDifferential,LinearMap.baseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]

 theorem originalDoubleFiniteH0_subtype [Module.Flat R K] (d : P →ₗ[R] Q)
    (x : TwoTermH0 (complexDifferential (K := K) d)) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ P x.val =
      (LinearMap.ker d).subtype.baseChange ℂ (originalDoubleFiniteH0 (K := K) d x) := by
  obtain ⟨y,rfl⟩ := (originalFiniteH0BaseChange (F := ℂ) (d.baseChange K)).surjective x
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero,Submodule.coe_zero]
  | add x y hx hy => simp only [map_add,Submodule.coe_add,hx,hy]
  | tmul z x =>
    obtain ⟨y,rfl⟩ := (originalFiniteH0BaseChange (F := K) d).surjective x
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero,TensorProduct.tmul_zero,Submodule.coe_zero]
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,Submodule.coe_add,hx,hy]
    | tmul a x =>
      simp only [originalFiniteH0BaseChange_tmul,
        originalDoubleFiniteH0_tmul,LinearMap.baseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,Algebra.smul_def]
      rfl

 theorem originalDoubleFiniteH1_mk (d : P →ₗ[R] Q)
    (x : complexTerm (R := R) (K := K) Q) :
    originalDoubleFiniteH1 (K := K) d (Submodule.Quotient.mk x) =
      (LinearMap.range d).mkQ.baseChange ℂ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ Q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [Submodule.Quotient.mk_zero,map_zero]
  | add x y hx hy => simp only [Submodule.Quotient.mk_add,map_add,hx,hy]
  | tmul z x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,Submodule.Quotient.mk_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,Submodule.Quotient.mk_add,map_add,hx,hy]
    | tmul a x =>
      simp only [originalDoubleFiniteH1_mk_tmul,LinearMap.baseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,Algebra.smul_def]
      rfl

end ArithCoh.Faltings.RiemannRochConstruction


set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original readback audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleCancel_natural,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0_subtype,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1_mk] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original double readback {name}: {axioms}"
