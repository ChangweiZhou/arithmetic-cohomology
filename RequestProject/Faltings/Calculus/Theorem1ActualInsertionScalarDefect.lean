import RequestProject.DRR.Divisor.CurveInsertionMaps
import RequestProject.DRR.InsertionMaps.BaseChange
import Mathlib.Analysis.Normed.Field.Basic
import Lean.LibrarySuggestions.Basic

-- Lean 4.28 suggestion-index export times out on this geometric theorem's
-- type. Exclude only its retrieval metadata; kernel checking is unchanged.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "arithmeticInsertion_fieldExtension_tmul"

set_option maxHeartbeats 8000000

/-!
# Faltings 1984, Theorem 1(iii): actual determinant-insertion scalar defect

The REAL algebraic insertion is `DRR.Divisor.arithmeticInsertion` on the
original integral S6 determinant lines of an LCI projective-flat curve.
It retains the entire integral H¹ and torsion and has a geometric
quotient `H⁰(E,N|E)`, not an independently chosen rank-one substitute.

Part I forms the scalar extension of precisely THAT insertion map,
rather than a new insertion chosen on the analytic fibres.
Pure-tensor compatibility is then proved, not a change of metric.

Part II takes the pinned `InsertionMaps.extensionInsertion_square`,
whose scalar is computed from both actual degreewise exact rows.
It proves the equality of the norm of the target determinant coordinate
and the norm of the source coordinate TIMES THE EXACT computed scalar:

  ||c_B(I_sigma(x))||
       = ||sigma(insertionScalar)|| * ||c_{A,C}(x)||.

The source coordinate includes (-1)^(rank A1 * rank C0).
The inverse determinant of H¹ is retained by the upstream insertion
scalar. The modulus-one sign is derived, not ignored.

This pins down the **algebraic** multiplicative defect that Faltings's
actual Green/residue metric must cancel. The abstract coordinate norms
here are NOT the separately constructed integrated H⁰/H¹ analytic
determinant norms; identifying them via the true GAGA, determinant
and theta/residue maps remains the independent Theorem 1(iii) problem.

No fake analytic isometry, GAGA equivalence, or Green metric equality
is stated as already proved in this file. Focused Lean verification is
required before accepting these new declarations.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

open ArithCoh.DRR.Divisor ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The original geometric integral insertion, base-changed along
an arbitrary field-valued algebra over O_K. In particular F=ℂ is
obtained from an actual infinite embedding K->ℂ, once its compatible
scalar tower has been installed.

This is NOT a separately selected generic-fibre determinant map. -/
noncomputable def arithmeticInsertion_fieldExtension
    {F : Type*} [Field F] [Algebra (𝓞 K) F] :
    (F ⊗[𝓞 K]
      (arithmeticLambdaLine C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) ⊗[𝓞 K]
       (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve
          E N (hN := hN)).lattice))
      ≃ₗ[F]
    (F ⊗[𝓞 K] arithmeticLambdaLine C N hN) :=
  TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl F F) (arithmeticInsertion C E N hN)

/-- The actual scalar-extended insertion acts on original geometric
pure tensors by extending the original S6 map, with no free scalar. -/
theorem arithmeticInsertion_fieldExtension_tmul
    {F : Type*} [Field F] [Algebra (𝓞 K) F]
    (z : F)
    (x :
      arithmeticLambdaLine C (twistDown E.ι N)
          (locallyRankOne_twistDown E.ι N E.cartier hN) ⊗[𝓞 K]
        (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve
          E N (hN := hN)).lattice) :
    arithmeticInsertion_fieldExtension C E N hN
        (z ⊗ₜ[𝓞 K] x) =
      z ⊗ₜ[𝓞 K] arithmeticInsertion C E N hN x := by
  exact TensorProduct.AlgebraTensorModule.congr_tmul
    (LinearEquiv.refl F F) (arithmeticInsertion C E N hN) z x

end ArithCoh.Faltings.Calculus

namespace ArithCoh.Faltings.Calculus

open ArithCoh.DRR.InsertionMaps
open ArithCoh.DRR.ComplexComparison
open ArithCoh.SerreLambda

variable {R K F : Type*} [CommRing R] [Field K] [NormedField F]
  [Algebra R K] [Algebra K F] [Algebra R F]
  [IsScalarTower R K F] [FaithfulSMul R K]

variable {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module R A0]
  [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0]
  [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1]

variable {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1}
  {dC : C0 →ₗ[R] C1}

variable
  (a0 : IntegralDeterminantData R K A0)
  (a1 : IntegralDeterminantData R K A1)
  (b0 : IntegralDeterminantData R K B0)
  (b1 : IntegralDeterminantData R K B1)
  (c0 : IntegralDeterminantData R K C0)
  (c1 : IntegralDeterminantData R K C1)
  (S : ExactTwoTerm dA dB dC)

/-- The exact scalar defect of the ACTUAL scalar-extended two-term
determinant insertion, in the independently constructed integral
determinant coordinates. No metric compatibility premise appears.

This statement is valid for any normed field F, including ℂ;
its scalar is not an invented analytic renormalization.
-/
theorem actualInsertion_coordinate_norm_defect
    (s0 : S.row0.Section) (s1 : S.row1.Section)
    (x : F ⊗[R]
      (LambdaLine a0.lattice a1.lattice ⊗[R]
       LambdaLine c0.lattice c1.lattice)) :
    ‖(extensionCoordinate (F := F) b0.lattice b1.lattice)
        (extensionInsertion (F := F)
          a0 a1 b0 b1 c0 c1 S s0 s1 x)‖ =
      ‖algebraMap K F
        (insertionScalar a0 a1 b0 b1 c0 c1 S s0 s1)‖ *
      ‖insertionSourceCoordinate (F := F)
        a0 a1 c0 c1 x‖ := by
  have h :=
    LinearMap.congr_fun
      (extensionInsertion_square (F := F)
        a0 a1 b0 b1 c0 c1 S s0 s1) x
  have hvalue :
      (extensionCoordinate (F := F) b0.lattice b1.lattice)
        (extensionInsertion (F := F)
          a0 a1 b0 b1 c0 c1 S s0 s1 x) =
      algebraMap K F
        (insertionScalar a0 a1 b0 b1 c0 c1 S s0 s1) *
      insertionSourceCoordinate (F := F)
        a0 a1 c0 c1 x := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearEquiv.coe_toLinearMap] using h
  rw [hvalue, norm_mul]

/-- The precise Koszul crossing sign on the source determinant
coordinate always has absolute value one. It cannot affect a
Hermitian isometry, although it remains essential for integral
map-level coherence and must not be dropped from the line map. -/
theorem actualInsertion_gradedSign_norm
    (n m : ℕ) : ‖(-1 : F) ^ (n * m)‖ = 1 := by
  simp

end ArithCoh.Faltings.Calculus
