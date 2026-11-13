import FaltingsRROriginalProductContractionRows
import FaltingsRRActualCompatibleProductCohomology

/-! CHECKED COMPONENT SOURCE. Specialize exact-row determinant naturality
to the literal originalComplexProduct. The two cochain inner products are
allowed to be unrelated coordinate choices. No isometry is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open scoped Classical TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.ComplexComparison ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
open ExtensionModel
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]
  {A0 A1 B0 B1 C0 C1 : Type}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC) (M : FiniteProjectiveModel R dA)
  [Module.Projective R (TwoTermH0 dC)]
local notation "d" => complexDifferential (K := K) M.d
local notation "e" => complexDifferential (K := K) (finiteExtension E M)
local notation "D" => complexDifferential (K := K) (differential E M)

#eval IO.eprintln "PRODUCT_CONTRACTION before originalProductContraction_range"

private theorem originalProductContraction_range : LinearMap.range ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (finiteExtension E M))) = LinearMap.range D := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC)).symm x, LinearMap.congr_fun (originalCompatibleDifferential_product E M) x⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC)) x, ?_⟩
    have h := LinearMap.congr_fun (originalCompatibleDifferential_product E M) ((originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC)) x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h.symm

#eval IO.eprintln "PRODUCT_CONTRACTION before originalProductContractionBoundary"

private def originalProductContractionBoundary :
    LinearMap.range ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (finiteExtension E M))) ≃ₗ[ℂ] LinearMap.range D where
  toFun x := ⟨x.val, (originalProductContraction_range (R := R) (K := K) E M) ▸ x.property⟩
  invFun x := ⟨x.val, (originalProductContraction_range (R := R) (K := K) E M).symm ▸ x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- The actual caller supplies these coordinate cores on the fixed tensor modules.
-- Use the same Core-derived algebraic interface as checked ScalarExtension137.
open scoped ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleProductL2

variable
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P0)]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P1)]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC))]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC))]

local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) M.P0) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := complexTerm (R := R) (K := K) M.P0)
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) M.P1) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := complexTerm (R := R) (K := K) M.P1)
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) (TwoTermH0 dC)) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := complexTerm (R := R) (K := K) (TwoTermH0 dC))
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC)) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) M.P0) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P0))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) M.P1) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) M.P1))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC)) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC)))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC)) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC)))

variable
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) M.P0)]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) M.P1)]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) (TwoTermH0 dC))]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC))]

#eval IO.eprintln "PRODUCT_CONTRACTION before originalCompatibleProduct_contraction_inverse"

/-- The product-INVERSE cochain arrow and the existing product H0/full-H1
maps satisfy the algebraic contraction square. -/
theorem originalCompatibleProduct_contraction_inverse :
    (cohomologyExteriorTransport (originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC)).symm (LinearEquiv.refl ℂ (complexTerm (R := R) (K := K) M.P1))).trans
      (cohomologyContraction D) =
    (cohomologyContraction (middleDifferential d e)).trans
      (cohomologyExteriorTransport (originalCompatibleProductH0 (R := R) (K := K) E M)
        (originalCompatibleProductH1 (R := R) (K := K) E M)) := by
  apply originalContraction_rowSquares (middleDifferential d e) D (originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC)).symm
    (LinearEquiv.refl ℂ (complexTerm (R := R) (K := K) M.P1)) (originalCompatibleProductH0 (R := R) (K := K) E M)
    (originalProductContractionBoundary (R := R) (K := K) E M) (originalCompatibleProductH1 (R := R) (K := K) E M)
  · ext x
    rfl
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (LinearMap.congr_fun (originalCompatibleDifferential_product E M) x).symm
  · ext x
    rfl
  · apply LinearMap.ext
    intro x
    exact originalCompatibleProductH1_mk (R := R) (K := K) E M x

#eval IO.eprintln "PRODUCT_CONTRACTION before originalCompatibleProduct_contraction"

/-- Exact forward-product receiver required by the original middle exterior
coordinate. The original H0/full-H1 arrows are those of ProductHom, not
newly selected cohomology equivalences. -/
theorem originalCompatibleProduct_contraction :
    (cohomologyExteriorTransport (originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC)) (LinearEquiv.refl ℂ (complexTerm (R := R) (K := K) M.P1))).trans
      ((cohomologyContraction (middleDifferential d e)).trans
        (cohomologyExteriorTransport (originalCompatibleProductH0 (R := R) (K := K) E M)
          (originalCompatibleProductH1 (R := R) (K := K) E M))) = cohomologyContraction D := by
  have hcancel :
      (cohomologyExteriorTransport (originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC)) (LinearEquiv.refl ℂ (complexTerm (R := R) (K := K) M.P1))).trans
        (cohomologyExteriorTransport (originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC)).symm (LinearEquiv.refl ℂ (complexTerm (R := R) (K := K) M.P1))) =
      LinearEquiv.refl ℂ (CohomologyLine (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC)) (complexTerm (R := R) (K := K) M.P1)) := by
    let a := Module.finBasis ℂ (complexTerm (R := R) (K := K) (M.P0 × TwoTermH0 dC))
    let b := Module.finBasis ℂ (complexTerm (R := R) (K := K) M.P1)
    apply LinearEquiv.ext
    intro x
    rw [← topLineVector_spans a b x]
    simp only [LinearEquiv.trans_apply, LinearEquiv.map_smul, LinearEquiv.refl_apply]
    congr 1
    rw [topLineVector_transport, topLineVector_transport]
    have ha : (a.map (originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC))).map (originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC)).symm = a := by
      apply Module.Basis.eq_of_apply_eq
      intro i
      exact (originalComplexProduct (R := R) (K := K) (P := M.P0) (Q := TwoTermH0 dC)).symm_apply_apply _
    have hb : b.map (LinearEquiv.refl ℂ (complexTerm (R := R) (K := K) M.P1)) = b := by
      apply Module.Basis.eq_of_apply_eq
      intro i
      rfl
    simp only [ha, hb]
  rw [← originalCompatibleProduct_contraction_inverse (R := R) (K := K) E M,
    ← LinearEquiv.trans_assoc, hcancel, LinearEquiv.refl_trans]

#eval IO.eprintln "PRODUCT_CONTRACTION declarations complete"
#print axioms originalCompatibleProduct_contraction_inverse
#print axioms originalCompatibleProduct_contraction

end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension


/-! Plain full-type and fatal transitive standard-axiom audit. -/
set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The original product contraction audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleProduct_contraction_inverse,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleProduct_contraction] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original product contraction {name}: {axioms}"
