import FaltingsRRActualFiniteCohomologyBaseChange
import FaltingsRRActualIntegralConeExterior

/-! Two successive applications of the ORIGINAL
flat-kernel and full-cokernel naturality maps. No new cohomology map is
selected, and no square is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.DRR.ComplexComparison
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]

#eval IO.eprintln "HORIZONTAL_DOUBLE before originalDoubleFiniteH0"

/-- Literal inverse flat kernel maps, followed by canonical scalar cancellation. -/
def originalDoubleFiniteH0 [Module.Flat R K] (d : P0 →ₗ[R] P1) :
    TwoTermH0 (complexDifferential (K := K) d) ≃ₗ[ℂ] ℂ ⊗[R] TwoTermH0 d :=
  (originalFiniteH0BaseChange (F := ℂ) (d.baseChange K)).symm.trans
    (((originalFiniteH0BaseChange (F := K) d).symm.baseChange K ℂ _ _).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ _))

#eval IO.eprintln "HORIZONTAL_DOUBLE before originalDoubleFiniteH1"

/-- Literal full cokernel maps, including all integral torsion before base change. -/
def originalDoubleFiniteH1 (d : P0 →ₗ[R] P1) :
    TwoTermH1 (complexDifferential (K := K) d) ≃ₗ[ℂ] ℂ ⊗[R] TwoTermH1 d :=
  (originalFiniteH1BaseChange (F := ℂ) (d.baseChange K)).trans
    (((originalFiniteH1BaseChange (F := K) d).baseChange K ℂ _ _).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ _))

#eval IO.eprintln "HORIZONTAL_DOUBLE before originalDoubleFiniteH0_tmul"

@[simp] theorem originalDoubleFiniteH0_tmul [Module.Flat R K]
    (d : P0 →ₗ[R] P1) (z : ℂ) (a : K) (x : TwoTermH0 d) :
    originalDoubleFiniteH0 (K := K) d
      (originalFiniteH0BaseChange (F := ℂ) (d.baseChange K)
        (z ⊗ₜ[K] originalFiniteH0BaseChange (F := K) d (a ⊗ₜ[R] x))) =
      (algebraMap K ℂ a * z) ⊗ₜ[R] x := by
  have hOuter := congrArg
    (fun y : ℂ ⊗[K] TwoTermH0 (d.baseChange K) =>
      TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ (TwoTermH0 d)
        (((originalFiniteH0BaseChange (R := R) (F := K) d).symm.baseChange K ℂ _ _) y))
    ((originalFiniteH0BaseChange (R := K) (F := ℂ) (d.baseChange K)).symm_apply_apply
      (z ⊗ₜ[K] originalFiniteH0BaseChange (R := R) (F := K) d (a ⊗ₜ[R] x)))
  have hInner := congrArg
    (fun y : K ⊗[R] TwoTermH0 d =>
      TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ (TwoTermH0 d) (z ⊗ₜ[K] y))
    ((originalFiniteH0BaseChange (R := R) (F := K) d).symm_apply_apply (a ⊗ₜ[R] x))
  exact hOuter.trans (hInner.trans (by
    simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def]))

#eval IO.eprintln "HORIZONTAL_DOUBLE before originalDoubleFiniteH1_mk_tmul"

@[simp] theorem originalDoubleFiniteH1_mk_tmul
    (d : P0 →ₗ[R] P1) (z : ℂ) (a : K) (x : P1) :
    originalDoubleFiniteH1 (K := K) d (Submodule.Quotient.mk (z ⊗ₜ[K] (a ⊗ₜ[R] x))) =
      (algebraMap K ℂ a * z) ⊗ₜ[R] (Submodule.Quotient.mk x : TwoTermH1 d) := by
  have hOuter := congrArg
    (fun y : ℂ ⊗[K] TwoTermH1 (d.baseChange K) =>
      TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ (TwoTermH1 d)
        (((originalFiniteH1BaseChange (R := R) (F := K) d).baseChange K ℂ _ _) y))
    (originalFiniteH1BaseChange_mk_tmul (R := K) (F := ℂ) (d.baseChange K) z (a ⊗ₜ[R] x))
  have hInner := congrArg
    (fun y : K ⊗[R] TwoTermH1 d =>
      TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ (TwoTermH1 d) (z ⊗ₜ[K] y))
    (originalFiniteH1BaseChange_mk_tmul (R := R) (F := K) d a x)
  exact hOuter.trans (hInner.trans (by
    simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def]))
#eval IO.eprintln "HORIZONTAL_DOUBLE before originalDoubleFiniteH0_naturality"


 theorem originalDoubleFiniteH0_naturality [Module.Flat R K]
    {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} (f : TwoTermHom d d')
    (x : TwoTermH0 (complexDifferential (K := K) d)) :
    originalDoubleFiniteH0 (K := K) d' ((originalComplexConeHom (K := K) f).H0map x) =
      (f.H0map.baseChange ℂ) (originalDoubleFiniteH0 (K := K) d x) := by
  obtain ⟨y,rfl⟩ := (originalFiniteH0BaseChange (F := ℂ) (d.baseChange K)).surjective x
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y w hy hw => simp only [map_add,hy,hw]
  | tmul z v =>
    obtain ⟨w,rfl⟩ := (originalFiniteH0BaseChange (F := K) d).surjective v
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero,TensorProduct.tmul_zero]
    | add y w hy hw => simpa only [map_add,TensorProduct.tmul_add] using congrArg₂ (·+·) hy hw
    | tmul a p =>
      have hK := originalFiniteH0BaseChange_naturality (R := R) (F := K) f (a ⊗ₜ[R] p)
      have hC := originalFiniteH0BaseChange_naturality (R := K) (F := ℂ)
        (originalConeScalarExtensionHom (F := K) f)
        (z ⊗ₜ[K] originalFiniteH0BaseChange (R := R) (F := K) d (a ⊗ₜ[R] p))
      have hNested :
          (originalComplexConeHom (K := K) f).H0map
            (originalFiniteH0BaseChange (R := K) (F := ℂ) (d.baseChange K)
              (z ⊗ₜ[K] originalFiniteH0BaseChange (R := R) (F := K) d (a ⊗ₜ[R] p))) =
          originalFiniteH0BaseChange (R := K) (F := ℂ) (d'.baseChange K)
            (z ⊗ₜ[K] originalFiniteH0BaseChange (R := R) (F := K) d'
              (a ⊗ₜ[R] f.H0map p)) :=
        hC.trans (congrArg
          (fun y => originalFiniteH0BaseChange (R := K) (F := ℂ) (d'.baseChange K) (z ⊗ₜ[K] y)) hK)
      have hPoint := congrArg (originalDoubleFiniteH0 (K := K) d') hNested
      exact (hPoint.trans (originalDoubleFiniteH0_tmul d' z a (f.H0map p))).trans
        (congrArg (fun y => (f.H0map.baseChange ℂ) y)
          (originalDoubleFiniteH0_tmul d z a p)).symm
#eval IO.eprintln "HORIZONTAL_DOUBLE before originalDoubleFiniteH1_naturality"


 theorem originalDoubleFiniteH1_naturality
    {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} (f : TwoTermHom d d')
    (x : TwoTermH1 (complexDifferential (K := K) d)) :
    originalDoubleFiniteH1 (K := K) d' ((originalComplexConeHom (K := K) f).H1map x) =
      (f.H1map.baseChange ℂ) (originalDoubleFiniteH1 (K := K) d x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero,Submodule.Quotient.mk_zero]
    | add x y hx hy => simp only [map_add,Submodule.Quotient.mk_add,hx,hy]
    | tmul z x =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero,map_zero,Submodule.Quotient.mk_zero]
      | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,Submodule.Quotient.mk_add,hx,hy]
      | tmul a p =>
        simp only [TwoTermHom.H1map_mk, originalComplexConeHom,
          originalConeScalarExtensionHom, LinearMap.baseChange_tmul,
          originalDoubleFiniteH1_mk_tmul]

#print axioms originalDoubleFiniteH0
#print axioms originalDoubleFiniteH1
#print axioms originalDoubleFiniteH0_tmul
#print axioms originalDoubleFiniteH1_mk_tmul
#print axioms originalDoubleFiniteH0_naturality
#print axioms originalDoubleFiniteH1_naturality

end ArithCoh.Faltings.RiemannRochConstruction


/-! Plain full-type and fatal transitive standard-axiom audit. -/
set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The original double base-change audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0_tmul,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1_mk_tmul,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0_naturality,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1_naturality] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original double base-change {name}: {axioms}"
