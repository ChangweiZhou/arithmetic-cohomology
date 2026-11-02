module

public import RequestProject.DRR.InsertionMaps.ExactRow
public import RequestProject.DRR.InsertionMaps.Tensor

/-!
# Integral determinant-line insertion for actual exact two-term complexes

The differential in split coordinates retains the off-diagonal extension map.
In particular this construction does not split cohomology or discard torsion
in the degree-one cokernel. The determinant map uses the two computed row
determinants, the inverse degree-one determinant and the explicit graded sign.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.InsertionMaps
open SerreLambda

section Differential
variable {R : Type*} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

/-- A degreewise short exact sequence with actual commuting differentials. -/
structure ExactTwoTerm (dA : A0 →ₗ[R] A1) (dB : B0 →ₗ[R] B1)
    (dC : C0 →ₗ[R] C1) where
  row0 : ExactRow R A0 B0 C0
  row1 : ExactRow R A1 B1 C1
  square_i : row1.i ∘ₗ dA = dB ∘ₗ row0.i
  square_q : row1.q ∘ₗ dB = dC ∘ₗ row0.q

namespace ExactTwoTerm
variable {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC) (s0 : E.row0.Section) (s1 : E.row1.Section)

def extensionMap : C0 →ₗ[R] A1 :=
  LinearMap.fst R A1 C1 ∘ₗ (E.row1.split s1).symm.toLinearMap ∘ₗ dB ∘ₗ s0.1

def splitDifferential : (A0 × C0) →ₗ[R] A1 × C1 :=
  (E.row1.split s1).symm.toLinearMap ∘ₗ dB ∘ₗ (E.row0.split s0).toLinearMap

/-- The actual extension survives as the upper-right block. -/
theorem splitDifferential_apply (a : A0) (c : C0) :
    E.splitDifferential s0 s1 (a,c) =
      (dA a + E.extensionMap s0 s1 c, dC c) := by
  have hi : (E.row1.split s1).symm (dB (E.row0.i a)) = (dA a, 0) := by
    apply (E.row1.split s1).injective
    rw [LinearEquiv.apply_symm_apply, E.row1.split_apply, map_zero, add_zero]
    exact (LinearMap.congr_fun E.square_i a).symm
  have hq : E.row1.q (dB (s0.1 c)) = dC c := by
    have hs : E.row0.q (s0.1 c) = c := LinearMap.congr_fun s0.2 c
    rw [show E.row1.q (dB (s0.1 c)) = dC (E.row0.q (s0.1 c)) from
      LinearMap.congr_fun E.square_q (s0.1 c), hs]
  change (E.row1.split s1).symm (dB (E.row0.i a + s0.1 c)) = _
  rw [map_add, map_add, hi]
  apply Prod.ext
  · rfl
  · change 0 + ((E.row1.split s1).symm (dB (s0.1 c))).2 = dC c
    rw [zero_add, E.row1.split_symm_snd, hq]

def splitToMiddle : TwoTermHom (E.splitDifferential s0 s1) dB where
  f0 := (E.row0.split s0).toLinearMap
  f1 := (E.row1.split s1).toLinearMap
  comm := by
    apply LinearMap.ext
    intro z
    change dB (E.row0.split s0 z) =
      E.row1.split s1 ((E.row1.split s1).symm (dB (E.row0.split s0 z)))
    exact (LinearEquiv.apply_symm_apply _ _).symm

/-- Genuine isomorphisms in both degrees induce isomorphisms on the full
kernel and cokernel, including any integral torsion. -/
theorem splitToMiddle_isQuasiIso : IsQuasiIso (E.splitToMiddle s0 s1) :=
  isQuasiIso_of_bijective _ (E.row0.split s0).bijective (E.row1.split s1).bijective

end ExactTwoTerm
end Differential

section Determinants
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (a0 : IntegralDeterminantData R K A0) (a1 : IntegralDeterminantData R K A1)
  (b0 : IntegralDeterminantData R K B0) (b1 : IntegralDeterminantData R K B1)
  (c0 : IntegralDeterminantData R K C0) (c1 : IntegralDeterminantData R K C1)
  (E : ExactTwoTerm dA dB dC)

/-- Degree one contributes the inverse determinant. -/
def insertionScalar (s0 : E.row0.Section) (s1 : E.row1.Section) : K :=
  rowScalar a0 b0 c0 E.row0 s0 * (rowScalar a1 b1 c1 E.row1 s1)⁻¹

omit [FaithfulSMul R K] in
theorem insertionScalar_ne_zero (s0 : E.row0.Section) (s1 : E.row1.Section) :
    insertionScalar a0 a1 b0 b1 c0 c1 E s0 s1 ≠ 0 :=
  mul_ne_zero (rowScalar_ne_zero a0 b0 c0 E.row0 s0)
    (inv_ne_zero (rowScalar_ne_zero a1 b1 c1 E.row1 s1))

theorem insertionScalar_lattices (s0 : E.row0.Section) (s1 : E.row1.Section) :
    (b0.lattice : Submodule R K) * (a1.lattice * c1.lattice : (Submodule R K)ˣ) =
      Submodule.span R {insertionScalar a0 a1 b0 b1 c0 c1 E s0 s1} *
        ((a0.lattice * c0.lattice : (Submodule R K)ˣ) * (b1.lattice : Submodule R K)) := by
  have hs : Submodule.span R {insertionScalar a0 a1 b0 b1 c0 c1 E s0 s1} *
      Submodule.span R {rowScalar a1 b1 c1 E.row1 s1} =
      Submodule.span R {rowScalar a0 b0 c0 E.row0 s0} := by
    rw [Submodule.span_mul_span, Set.singleton_mul, Set.image_singleton]
    congr 1
    unfold insertionScalar
    rw [mul_assoc, inv_mul_cancel₀ (rowScalar_ne_zero a1 b1 c1 E.row1 s1), mul_one]
  rw [rowScalar_lattices a0 b0 c0 E.row0 s0, rowScalar_lattices a1 b1 c1 E.row1 s1]
  calc
    _ = Submodule.span R {rowScalar a0 b0 c0 E.row0 s0} *
        ((a0.lattice * c0.lattice : (Submodule R K)ˣ) *
          (a1.lattice * c1.lattice : (Submodule R K)ˣ)) := by simp only [Units.val_mul, mul_assoc]
    _ = (Submodule.span R {insertionScalar a0 a1 b0 b1 c0 c1 E s0 s1} *
        Submodule.span R {rowScalar a1 b1 c1 E.row1 s1}) *
        ((a0.lattice * c0.lattice : (Submodule R K)ˣ) *
          (a1.lattice * c1.lattice : (Submodule R K)ˣ)) := by rw [hs]
    _ = _ := by simp only [Units.val_mul]; ac_rfl

/-- The integral insertion map on the actual tensor determinant lines. -/
def twoTermInsertionMap (s0 : E.row0.Section) (s1 : E.row1.Section) :
    (LambdaLine a0.lattice a1.lattice ⊗[R] LambdaLine c0.lattice c1.lattice) ≃ₗ[R]
      LambdaLine b0.lattice b1.lattice :=
  (gradedTensorLambda a0.lattice a1.lattice c0.lattice c1.lattice a1.rank c0.rank).trans
    (lambdaTransportFromScalar (a0.lattice * c0.lattice) (a1.lattice * c1.lattice)
      b0.lattice b1.lattice (insertionScalar a0 a1 b0 b1 c0 c1 E s0 s1)
      (insertionScalar_ne_zero a0 a1 b0 b1 c0 c1 E s0 s1)
      (insertionScalar_lattices a0 a1 b0 b1 c0 c1 E s0 s1))

@[simp] theorem twoTermInsertionMap_coordinate (s0 : E.row0.Section) (s1 : E.row1.Section)
    (x : LambdaLine a0.lattice a1.lattice) (y : LambdaLine c0.lattice c1.lattice) :
    (lambdaLatticeEquiv b0.lattice b1.lattice
      (twoTermInsertionMap a0 a1 b0 b1 c0 c1 E s0 s1 (x ⊗ₜ[R] y)) : K) =
      (insertionScalar a0 a1 b0 b1 c0 c1 E s0 s1 * (-1 : K) ^ (a1.rank * c0.rank)) *
        ((lambdaLatticeEquiv a0.lattice a1.lattice x : K) *
          (lambdaLatticeEquiv c0.lattice c1.lattice y : K)) := by
  unfold twoTermInsertionMap
  rw [LinearEquiv.trans_apply, lambdaTransportFromScalar_coordinate,
    gradedTensorLambda_coordinate, mul_assoc]

theorem twoTermInsertionMap_section_independent
    (s0 t0 : E.row0.Section) (s1 t1 : E.row1.Section) :
    twoTermInsertionMap a0 a1 b0 b1 c0 c1 E t0 t1 =
      twoTermInsertionMap a0 a1 b0 b1 c0 c1 E s0 s1 := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  apply (lambdaLatticeEquiv b0.lattice b1.lattice).injective
  apply Subtype.ext
  simp only [LinearEquiv.coe_toLinearMap, twoTermInsertionMap_coordinate, insertionScalar,
    rowScalar_section_independent a0 b0 c0 E.row0 s0 t0,
    rowScalar_section_independent a1 b1 c1 E.row1 s1 t1]

/-- Only integral projective sections are chosen. The preceding theorem
proves independence of both choices. -/
def canonicalInsertionMap [Module.Projective R C0] [Module.Projective R C1] :
    (LambdaLine a0.lattice a1.lattice ⊗[R] LambdaLine c0.lattice c1.lattice) ≃ₗ[R]
      LambdaLine b0.lattice b1.lattice :=
  twoTermInsertionMap a0 a1 b0 b1 c0 c1 E E.row0.chooseSection E.row1.chooseSection

end Determinants
end ArithCoh.DRR.InsertionMaps
