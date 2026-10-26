import FaltingsRRActualCompatibleExtensionCohomology
import FaltingsRRActualDualRowDeterminant
import RequestProject.DRR.ComplexComparison.ExteriorComparison

/-! PRIVATE SOURCE ONLY / UNCOMPILED.

The cochain coefficient of the actual reference-frame reversal, after only
the exterior-degree identifications. The reference frames are required to
be literal evaluation-dual frames, an equality supplied for the arithmetic
model by originalComplexDualTerm_basis. No coefficient or norm equality is
assumed. The sign (-1)^ε is retained in the exact coefficient theorem and
is removed only by the final norm calculation.

The core statement uses matching Fin indices. The final wrapper permits
different Fin lengths and derives their equality from the actual bases;
no identification of different determinant degrees is postulated.
-/
noncomputable section
set_option autoImplicit false
open Module ArithCoh.FiniteHermitian ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.DRR.ComplexComparison
open scoped Classical TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction
open OriginalCompatibleExtension

private theorem originalTopLineCoordinate_vector
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {n m : ℕ}
    (a a' : Basis (Fin n) ℂ V) (b b' : Basis (Fin m) ℂ W) :
    topLineCoordinate a b (topLineVector a' b') = a.det a' * b'.det b := by
  rw [topLineVector_change a b a' b' rfl rfl]
  simp only [finCongr_refl, Basis.reindex_refl, map_smul,
    topLineCoordinate, topLineVector, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, detLineCoordinate_detLineVector,
    smul_eq_mul, mul_one]

private theorem originalReferencePairingMatrix_eq_one
    {V D : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup D] [Module ℂ D] {n : ℕ}
    (e : D ≃ₗ[ℂ] Module.Dual ℂ V)
    (c : Basis (Fin n) ℂ D) (a : Basis (Fin n) ℂ V)
    (h : c.map e = a.dualBasis) :
    originalPairingMatrix e.toLinearMap c a = 1 := by
  ext i j
  have hi := congrArg (fun b : Basis (Fin n) ℂ (Module.Dual ℂ V) => b i) h
  have hi' : e (c i) = a.dualBasis i := by
    simpa only [Basis.map_apply] using hi
  change e (c i) (a j) = (1 : Matrix (Fin n) (Fin n) ℂ) i j
  rw [hi', Basis.dualBasis_apply_self]
  simp only [Matrix.one_apply, eq_comm]

section Reversal
variable {V0 V1 D0 D1 : Type*}
  [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1]
  [AddCommGroup D0] [Module ℂ D0] [AddCommGroup D1] [Module ℂ D1]
  {n m : ℕ}
  (ε : ℕ)
  (a0 : Basis (Fin n) ℂ V0) (a1 : Basis (Fin m) ℂ V1)
  (c0 : Basis (Fin m) ℂ D0) (c1 : Basis (Fin n) ℂ D1)

/-- The specified cochain reversal transported only through actual exterior
degree equalities. Its sole reference scalar is the explicit Koszul sign. -/
def originalReferenceCochainReversal :
    CohomologyLine V0 V1 ≃ₗ[ℂ] CohomologyLine D0 D1 :=
  (lineDegree a0 a1).symm.trans
    ((coordinateDetTransport a0 a1 c0 c1
      (Units.mk0 ((-1 : ℂ)^ε) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))).trans
        (lineDegree c0 c1))

/-- The original reference-frame generator has its sign, before any norm. -/
theorem originalReferenceCochainReversal_reference :
    originalReferenceCochainReversal ε a0 a1 c0 c1 (topLineVector a0 a1) =
      (-1 : ℂ)^ε • topLineVector c0 c1 := by
  apply (topLineCoordinate c0 c1).injective
  simp only [originalReferenceCochainReversal, topLineCoordinate, topLineVector,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply, map_smul]
  simp only [coordinateDetTransport_square, detLineCoordinate_detLineVector,
    Units.val_mk0, smul_eq_mul, mul_one]

/-- Both tensor/dual frame changes, in their actual opposite directions.
This is the exact complex coefficient, not merely its absolute value. -/
theorem originalReferenceCochainReversal_coefficient
    (A0 : Basis (Fin n) ℂ V0) (A1 : Basis (Fin m) ℂ V1)
    (C0 : Basis (Fin m) ℂ D0) (C1 : Basis (Fin n) ℂ D1) :
    topLineCoordinate C0 C1
      (originalReferenceCochainReversal ε a0 a1 c0 c1 (topLineVector A0 A1)) =
      (-1 : ℂ)^ε * (a0.det A0 * A1.det a1) * (C0.det c0 * c1.det C1) := by
  rw [topLineVector_change a0 a1 A0 A1 rfl rfl]
  simp only [finCongr_refl, Basis.reindex_refl, map_smul]
  rw [originalReferenceCochainReversal_reference, map_smul,
    originalTopLineCoordinate_vector]
  simp only [smul_eq_mul]
  ring

/-- In arbitrary retained frames, the original reversal coefficient is the
degree-one pairing determinant divided by the degree-zero pairing
determinant. The only hypotheses identify the REFERENCE frames with their
evaluation-dual frames; no scalar or norm compatibility is assumed. -/
theorem originalReferenceCochainReversal_coefficient_norm
    (e0 : D0 ≃ₗ[ℂ] Module.Dual ℂ V1)
    (e1 : D1 ≃ₗ[ℂ] Module.Dual ℂ V0)
    (h0 : c0.map e0 = a1.dualBasis)
    (h1 : c1.map e1 = a0.dualBasis)
    (A0 : Basis (Fin n) ℂ V0) (A1 : Basis (Fin m) ℂ V1)
    (C0 : Basis (Fin m) ℂ D0) (C1 : Basis (Fin n) ℂ D1) :
    ‖topLineCoordinate C0 C1
      (originalReferenceCochainReversal ε a0 a1 c0 c1 (topLineVector A0 A1))‖ =
      ‖(originalPairingMatrix e1.toLinearMap C1 A0).det‖ /
        ‖(originalPairingMatrix e0.toLinearMap C0 A1).det‖ := by
  have hp0 : ‖(originalPairingMatrix e0.toLinearMap C0 A1).det‖ =
      ‖c0.det C0‖ * ‖a1.det A1‖ := by
    rw [originalPairingMatrix_change_norm e0.toLinearMap c0 C0 a1 A1,
      originalReferencePairingMatrix_eq_one e0 c0 a1 h0,
      Matrix.det_one, norm_one, mul_one]
  have hp1 : ‖(originalPairingMatrix e1.toLinearMap C1 A0).det‖ =
      ‖c1.det C1‖ * ‖a0.det A0‖ := by
    rw [originalPairingMatrix_change_norm e1.toLinearMap c1 C1 a0 A0,
      originalReferencePairingMatrix_eq_one e1 c1 a0 h1,
      Matrix.det_one, norm_one, mul_one]
  have hA : ‖A1.det a1‖ * ‖a1.det A1‖ = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) (Basis.det_mul_det A1 a1 A1)
    simpa only [norm_mul, Basis.det_self, norm_one] using h
  have hC : ‖C0.det c0‖ * ‖c0.det C0‖ = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) (Basis.det_mul_det C0 c0 C0)
    simpa only [norm_mul, Basis.det_self, norm_one] using h
  have hAne : ‖a1.det A1‖ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hA
    exact zero_ne_one hA
  have hCne : ‖c0.det C0‖ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hC
    exact zero_ne_one hC
  rw [originalReferenceCochainReversal_coefficient, hp1, hp0]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  apply (eq_div_iff (mul_ne_zero hCne hAne)).mpr
  calc
    ‖a0.det A0‖ * ‖A1.det a1‖ * (‖C0.det c0‖ * ‖c1.det C1‖) *
        (‖c0.det C0‖ * ‖a1.det A1‖) =
      (‖A1.det a1‖ * ‖a1.det A1‖) * (‖C0.det c0‖ * ‖c0.det C0‖) *
        (‖c1.det C1‖ * ‖a0.det A0‖) := by ring
    _ = ‖c1.det C1‖ * ‖a0.det A0‖ := by rw [hA, hC, one_mul, one_mul]

/-- The actual cochain spaces, rather than supplied rank equalities, identify
the reference lengths with any other retained paired-frame lengths. Since
the vector and coordinate live in CohomologyLine, no degree casts occur. -/
theorem originalReferenceCochainReversal_coefficient_norm_anyBasis
    (e0 : D0 ≃ₗ[ℂ] Module.Dual ℂ V1)
    (e1 : D1 ≃ₗ[ℂ] Module.Dual ℂ V0)
    (h0 : c0.map e0 = a1.dualBasis)
    (h1 : c1.map e1 = a0.dualBasis)
    {n' m' : ℕ}
    (A0 : Basis (Fin n') ℂ V0) (A1 : Basis (Fin m') ℂ V1)
    (C0 : Basis (Fin m') ℂ D0) (C1 : Basis (Fin n') ℂ D1) :
    ‖topLineCoordinate C0 C1
      (originalReferenceCochainReversal ε a0 a1 c0 c1 (topLineVector A0 A1))‖ =
      ‖(originalPairingMatrix e1.toLinearMap C1 A0).det‖ /
        ‖(originalPairingMatrix e0.toLinearMap C0 A1).det‖ := by
  have hn : n' = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (A0.indexEquiv a0)
  have hm : m' = m := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (A1.indexEquiv a1)
  subst n' m'
  exact originalReferenceCochainReversal_coefficient_norm ε a0 a1 c0 c1
    e0 e1 h0 h1 A0 A1 C0 C1

end Reversal
end ArithCoh.Faltings.RiemannRochConstruction
