module

public import RequestProject.SerreLambda.IntegralDualDeterminant
public import RequestProject.SerreLambda.IntegralDeterminantComposition
public import RequestProject.NumberField.P1Duality

/-!
# Residue-normalized integral determinant duality on the P¹ finite model

The maps below use the actual residue pairing of `O(n)`, transported through
the established two-chart cohomology coordinates. In both degrees the map is
proved to send the complementary monomial basis to the evaluation dual basis.
The integral determinant map is then constructed using the same corrected
ordinary-dual and cone-transport operations as the arithmetic Serre map.
Its normalization is an equality of integral line maps, before Picard classes.

This finite-model regression does not identify the arithmetic S3B construction
with the two-chart residue construction: that geometric comparison is a
separate obligation.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open ArithCoh.P1Cech

namespace ArithCoh.SerreLambda

section Residue

variable (R : Type*) [CommRing R] (n : ℤ)

/-- Degree zero of the genuine residue comparison on the finite P¹ model. -/
def p1ResidueFiniteTrace0 :
    Pn0 R (-n - 2) ≃ₗ[R] Module.Dual R (Pn1 R n) :=
  ((h0Equiv R R (-n - 2)).symm.trans (serreDualityH0 R R n)).trans
    (h1Equiv R R n).symm.dualMap

/-- Degree one of the genuine residue comparison on the finite P¹ model. -/
def p1ResidueFiniteTrace1 :
    Pn1 R (-n - 2) ≃ₗ[R] Module.Dual R (Pn0 R n) :=
  ((h1Equiv R R (-n - 2)).symm.trans (serreDualityH1 R R n)).trans
    (h0Equiv R R n).symm.dualMap

@[simp] theorem p1ResidueFiniteTrace0_apply
    (s : H0 R R (-n - 2)) (η : H1 R R n) :
    p1ResidueFiniteTrace0 R n (h0Equiv R R (-n - 2) s)
      (h1Equiv R R n η) = serrePairing' R R n s η := by
  simp [p1ResidueFiniteTrace0]

@[simp] theorem p1ResidueFiniteTrace1_apply
    (η : H1 R R (-n - 2)) (s : H0 R R n) :
    p1ResidueFiniteTrace1 R n (h1Equiv R R (-n - 2) η)
      (h0Equiv R R n s) = serrePairing R R n s η := by
  simp [p1ResidueFiniteTrace1]

/-- The normalized trace has the identity Gram matrix on actual monomial
classes, including the nonnegative-twist regime. -/
theorem p1ResidueFiniteTrace1_basis
    (i : Fin (h0rank n)) (j : Fin (h1rank (-n - 2))) :
    p1ResidueFiniteTrace1 R n
      (h1Equiv R R (-n - 2) (h1Basis R (-n - 2) j))
      (h0Equiv R R n (h0Basis R n i)) =
        if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  rw [p1ResidueFiniteTrace1_apply]
  exact serrePairing_basis n i j

/-- The complementary, negative-twist regime has the same positive residue
normalization. No scalar or desired determinant map is an input. -/
theorem p1ResidueFiniteTrace0_basis
    (i : Fin (h0rank (-n - 2))) (j : Fin (h1rank n)) :
    p1ResidueFiniteTrace0 R n
      (h0Equiv R R (-n - 2) (h0Basis R (-n - 2) i))
      (h1Equiv R R n (h1Basis R n j)) =
        if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  rw [p1ResidueFiniteTrace0_apply, h1Basis_apply, serrePairing'_mk,
    h0Basis_apply, resPairC'_single_left]
  simp only [Finsupp.single_apply, smul_eq_mul, mul_one]
  split_ifs <;> first | rfl | omega

/-- The two residue maps form an actual homotopy equivalence with the
negative-transpose dual of the standard finite model of `O(n)`. -/
def p1ResidueFiniteTrace :
    TwoTermHomotopyEquiv (PnD R R (-n - 2)) (DRR.dualD (PnD R R n)) where
  hom := {
    f0 := (p1ResidueFiniteTrace0 R n).toLinearMap
    f1 := (p1ResidueFiniteTrace1 R n).toLinearMap
    comm := by simp [PnD] }
  inv := {
    f0 := (p1ResidueFiniteTrace0 R n).symm.toLinearMap
    f1 := (p1ResidueFiniteTrace1 R n).symm.toLinearMap
    comm := by simp [PnD] }
  homInvId := {
    h := 0
    h0 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id] }
  invHomId := {
    h := 0
    h0 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id] }

end Residue

section Integral

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  (n : ℤ)
  (p0 : IntegralDeterminantData R K (Pn0 R n))
  (p1 : IntegralDeterminantData R K (Pn1 R n))
  (q0 : IntegralDeterminantData R K (Pn0 R (-n - 2)))
  (q1 : IntegralDeterminantData R K (Pn1 R (-n - 2)))

/-- Integral P¹ Serre determinant map formed from the actual residue inverse.
The differential, trace and inverse are constructed, not supplied as premises. -/
def p1ResidueSerreLambda :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  (integralDualDeterminant p0 p1 (PnD R R n)).trans
    (twoTermDetTransport p1.dual p0.dual q0 q1
      (p1ResidueFiniteTrace R n).inv (p1ResidueFiniteTrace R n).symm.isQuasiIso)

/-- Applying the actual residue determinant coordinates to the actual
integral line map gives ordinary evaluation, with scalar exactly `+1`.
This tests line maps in every twist, rather than ranks or ideal classes. -/
theorem p1ResidueSerreLambda_normalization :
    (p1ResidueSerreLambda n p0 p1 q0 q1).trans
      (twoTermDetTransport q0 q1 p1.dual p0.dual
        (p1ResidueFiniteTrace R n).hom (p1ResidueFiniteTrace R n).isQuasiIso) =
      lambdaReversalDualRaw p0.lattice p1.lattice := by
  unfold p1ResidueSerreLambda
  rw [LinearEquiv.trans_assoc, ← twoTermDetTransport_comp]
  rw [← twoTermDetTransport_homotopy p1.dual p0.dual p1.dual p0.dual
    (p1ResidueFiniteTrace R n).invHomId
    ((p1ResidueFiniteTrace R n).isQuasiIso.comp
      (p1ResidueFiniteTrace R n).symm.isQuasiIso)
    (isQuasiIso_id _)]
  rw [twoTermDetTransport_id, LinearEquiv.trans_refl]
  exact integralDualDeterminant_zero p0 p1

/-- Pure tensors record the exact evaluation value of the normalized line
map in residue coordinates, with no unresolved unit factor. -/
theorem p1ResidueSerreLambda_normalization_tmul
    (x : ↥(p0.lattice : Submodule R K)) (φ : Module.Dual R p1.lattice) :
    twoTermDetTransport q0 q1 p1.dual p0.dual
        (p1ResidueFiniteTrace R n).hom (p1ResidueFiniteTrace R n).isQuasiIso
        (p1ResidueSerreLambda n p0 p1 q0 q1 (x ⊗ₜ[R] φ)) =
      p1.dualEquiv.symm φ ⊗ₜ[R] determinantBidualEvaluation p0.lattice x := by
  have h := congrArg (fun e => e (x ⊗ₜ[R] φ))
    (p1ResidueSerreLambda_normalization n p0 p1 q0 q1)
  exact h.trans (lambdaReversalDualRaw_tmul p0.lattice p1.lattice x φ)

end Integral

end ArithCoh.SerreLambda
