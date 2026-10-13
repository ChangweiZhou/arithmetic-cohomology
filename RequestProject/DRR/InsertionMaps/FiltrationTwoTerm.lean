module

public import RequestProject.DRR.InsertionMaps.RowFiltrationDeterminantCore
public import RequestProject.DRR.InsertionMaps.Filtration

/-!
# Graded determinant coherence for actual two-term filtrations

The input is four actual degreewise exact sequences with commuting
differentials and compatible filtration squares in each degree. The row
determinants and rank equalities are derived. Their degree-one inverses and
graded signs give equality of the actual integral insertion maps.
The differentials, including their extension blocks and full cokernels,
remain part of the supplied models; no splitting of cohomology is used.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.InsertionMaps
open SerreLambda

section TwoTerm
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A0 A1 B0 B1 C0 C1 D0 D1 E0 E1 F0 F1 : Type*}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup D0] [Module R D0] [AddCommGroup D1] [Module R D1]
  [AddCommGroup E0] [Module R E0] [AddCommGroup E1] [Module R E1]
  [AddCommGroup F0] [Module R F0] [AddCommGroup F1] [Module R F1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  {dD : D0 →ₗ[R] D1} {dE : E0 →ₗ[R] E1} {dF : F0 →ₗ[R] F1}
  (a0 : IntegralDeterminantData R K A0) (a1 : IntegralDeterminantData R K A1)
  (b0 : IntegralDeterminantData R K B0) (b1 : IntegralDeterminantData R K B1)
  (c0 : IntegralDeterminantData R K C0) (c1 : IntegralDeterminantData R K C1)
  (d0 : IntegralDeterminantData R K D0) (d1 : IntegralDeterminantData R K D1)
  (e0 : IntegralDeterminantData R K E0) (e1 : IntegralDeterminantData R K E1)
  (f0 : IntegralDeterminantData R K F0) (f1 : IntegralDeterminantData R K F1)
  (P : ExactTwoTerm dA dB dC) (Q : ExactTwoTerm dB dD dE)
  (U : ExactTwoTerm dC dF dE) (V : ExactTwoTerm dA dD dF)
  (H0 : FiltrationSquare P.row0 Q.row0 U.row0 V.row0)
  (H1 : FiltrationSquare P.row1 Q.row1 U.row1 V.row1)

include H0 H1 in
/-- The actual degree-zero determinant product and inverse degree-one
product both respect the filtration. -/
theorem insertionScalar_filtration
    (s0 : P.row0.Section) (s1 : P.row1.Section)
    (t0 : Q.row0.Section) (t1 : Q.row1.Section)
    (r0 : U.row0.Section) (r1 : U.row1.Section)
    (w0 : V.row0.Section) (w1 : V.row1.Section) :
    insertionScalar b0 b1 d0 d1 e0 e1 Q t0 t1 *
        insertionScalar a0 a1 b0 b1 c0 c1 P s0 s1 =
      insertionScalar a0 a1 d0 d1 f0 f1 V w0 w1 *
        insertionScalar c0 c1 f0 f1 e0 e1 U r0 r1 := by
  unfold insertionScalar
  calc
    _ = (rowScalar b0 d0 e0 Q.row0 t0 * rowScalar a0 b0 c0 P.row0 s0) *
        (rowScalar b1 d1 e1 Q.row1 t1 * rowScalar a1 b1 c1 P.row1 s1)⁻¹ := by
      rw [mul_inv_rev]
      ring
    _ = (rowScalar a0 d0 f0 V.row0 w0 * rowScalar c0 f0 e0 U.row0 r0) *
        (rowScalar a1 d1 f1 V.row1 w1 * rowScalar c1 f1 e1 U.row1 r1)⁻¹ := by
      rw [rowScalar_filtration a0 b0 c0 d0 e0 f0 H0 s0 t0 r0 w0,
        rowScalar_filtration a1 b1 c1 d1 e1 f1 H1 s1 t1 r1 w1]
    _ = _ := by
      rw [mul_inv_rev]
      ring

/-- Equality of the two graded insertion signs follows from the actual
row ranks; no sign equality is part of the input. -/
theorem filtrationSign
    (s1 : P.row1.Section) (r0 : U.row0.Section) :
    (-1 : K) ^ (b1.rank * e0.rank) * (-1 : K) ^ (a1.rank * c0.rank) =
      (-1 : K) ^ (a1.rank * f0.rank) * (-1 : K) ^ (c1.rank * e0.rank) := by
  have hp := rowRankEquality a1 b1 c1 P.row1 s1
  have hu := rowRankEquality c0 f0 e0 U.row0 r0
  rw [← hp, ← hu, Nat.add_mul, Nat.mul_add, pow_add, pow_add]
  ring

variable [FaithfulSMul R K]

include H0 H1 in
/-- The independently constructed integral determinant insertion maps
agree through the actual filtration, including the degree-one sign. -/
theorem twoTermInsertionMap_filtration
    (s0 : P.row0.Section) (s1 : P.row1.Section)
    (t0 : Q.row0.Section) (t1 : Q.row1.Section)
    (r0 : U.row0.Section) (r1 : U.row1.Section)
    (w0 : V.row0.Section) (w1 : V.row1.Section) :
    ((twoTermInsertionMap a0 a1 b0 b1 c0 c1 P s0 s1).rTensor
      (LambdaLine e0.lattice e1.lattice)).trans
        (twoTermInsertionMap b0 b1 d0 d1 e0 e1 Q t0 t1) =
      (TensorProduct.assoc R (LambdaLine a0.lattice a1.lattice)
        (LambdaLine c0.lattice c1.lattice) (LambdaLine e0.lattice e1.lattice)).trans
        (((twoTermInsertionMap c0 c1 f0 f1 e0 e1 U r0 r1).lTensor
          (LambdaLine a0.lattice a1.lattice)).trans
            (twoTermInsertionMap a0 a1 d0 d1 f0 f1 V w0 w1)) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext_threefold
  intro x y z
  apply (lambdaLatticeEquiv d0.lattice d1.lattice).injective
  apply Subtype.ext
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.rTensor_tmul, LinearEquiv.lTensor_tmul, TensorProduct.assoc_tmul,
    twoTermInsertionMap_coordinate]
  have hs := insertionScalar_filtration a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1
    P Q U V H0 H1 s0 s1 t0 t1 r0 r1 w0 w1
  have hsign := filtrationSign a1 b1 c0 c1 e0 f0 P U s1 r0
  calc
    _ = (insertionScalar b0 b1 d0 d1 e0 e1 Q t0 t1 *
          insertionScalar a0 a1 b0 b1 c0 c1 P s0 s1) *
        ((-1 : K) ^ (b1.rank * e0.rank) * (-1 : K) ^ (a1.rank * c0.rank)) *
        ((lambdaLatticeEquiv a0.lattice a1.lattice x : K) *
          (lambdaLatticeEquiv c0.lattice c1.lattice y : K) *
            (lambdaLatticeEquiv e0.lattice e1.lattice z : K)) := by ring
    _ = _ := by rw [hs, hsign]; ring

include H0 H1 in
/-- Projective quotient terms give the canonical insertion comparison,
with the arbitrary integral splitting choices already eliminated. -/
theorem canonicalInsertionMap_filtration
    [Module.Projective R C0] [Module.Projective R C1]
    [Module.Projective R E0] [Module.Projective R E1]
    [Module.Projective R F0] [Module.Projective R F1] :
    ((canonicalInsertionMap a0 a1 b0 b1 c0 c1 P).rTensor
      (LambdaLine e0.lattice e1.lattice)).trans
        (canonicalInsertionMap b0 b1 d0 d1 e0 e1 Q) =
      (TensorProduct.assoc R (LambdaLine a0.lattice a1.lattice)
        (LambdaLine c0.lattice c1.lattice) (LambdaLine e0.lattice e1.lattice)).trans
        (((canonicalInsertionMap c0 c1 f0 f1 e0 e1 U).lTensor
          (LambdaLine a0.lattice a1.lattice)).trans
            (canonicalInsertionMap a0 a1 d0 d1 f0 f1 V)) := by
  unfold canonicalInsertionMap
  exact twoTermInsertionMap_filtration a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1
    P Q U V H0 H1 _ _ _ _ _ _ _ _

end TwoTerm
end ArithCoh.DRR.InsertionMaps
