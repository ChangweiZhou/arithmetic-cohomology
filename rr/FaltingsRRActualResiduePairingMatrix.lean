import FaltingsRRActualCanonicalResidueEvaluation
import FaltingsRRActualDualRowDeterminant

/-! PRIVATE SOURCE ONLY / UNCOMPILED.
The finite residue pairing in the SAME original unit/numerator frames.
Its definition uses the genuine dfG/fG vector already fixed by the local
adjunction chart, not a vector chosen to force trace value one.  This file
proves only its literal evaluated determinant.  Identification with the
original S6/cone quotient pairing remains the separate actual trace theorem.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open scoped Classical TensorProduct Topology
local macro "resPointLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (resPointLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (resPointLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (w : InfinitePlace K)
  (p : (resPointLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (resPointLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (resPointLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "Lω" => (resPointLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
local instance : Fintype J := Fintype.ofFinite _
local notation "hS" => arithmeticSerreTarget_locallyRankOne C _ (E).cartier
local notation "n" => (originalSupportedCanonicalDetData C₀ E S hS).rank
local notation "b" => originalSupportedCanonicalPointBasis C₀ E S hS w.embedding
local notation "c[" j "]" => actualRRHorizontalCanonicalResiduePointCoordinate
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p hp omega_rel eOmega
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "a[" j "]" => actualRRHorizontalCanonicalResiduePointWeight
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p omega_rel
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "ha[" j "]" => actualRRHorizontalCanonicalResiduePointWeight_pos
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p omega_rel
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "η[" j "]" => actualRRHorizontalCanonicalResidueVector C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp j
local notation "G[" j "]" => actualRRHorizontalCanonicalResidueMultiplier C hregular hdim hSmooth
  P A hConnected w p hp j
local notation "e" => actualRRSupportFramePointIndex C₀ E w.embedding S hS
  (fun j => c[j]) (fun j => a[j]) (fun j => ha[j])


/-- Total original quotient evaluation in the genuine dfG/fG coordinates. -/
def actualRRCanonicalResidueEvaluationEquiv :
    HR (baseHom (complexFibreMap C₀ w.embedding))
      (restrictQuot (arithmeticComplexSupportInclusion C₀ w.embedding E)
        (complexLine C₀ w.embedding S)) 0 ≃ₗ[ℂ] (J → ℂ) :=
  (actualRRRestrictionPointEvaluationEquiv C₀ E w.embedding S).trans
    (LinearEquiv.piCongrRight fun j => actualRRHorizontalResidueCoefficient
      C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp j)

@[simp] theorem actualRRCanonicalResidueEvaluationEquiv_apply (x) (j : J) :
    actualRRCanonicalResidueEvaluationEquiv C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp x j =
    actualRRHorizontalResidueCoefficient C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp j
        (actualRRRestrictionPointEvaluation C₀ E w.embedding S j x) := rfl

/-- The actual numerator row ordering, named only to expose the forced unit
reindex below.  This is the identical `e` in R_eta, not a support reorder. -/
abbrev actualRRCanonicalResiduePointIndex := e

/-- The only reindex is forced by the two existing original support index
maps; the two lists of support points themselves are unchanged. -/
def actualRRCanonicalResidueUnitIndex :
    Fin (originalSupportedUnitDetData C₀ E).rank ≃ Fin n :=
  (actualRRRestrictionUnitPointIndexEquiv C₀ E w.embedding).trans (e).symm

local notation "uE" => actualRRRestrictionUnitMetricEvaluationEquiv C₀ E w.embedding
local notation "rE" => actualRRCanonicalResidueEvaluationEquiv C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp
local notation "jE" => actualRRCanonicalResidueUnitIndex C hregular hdim hSmooth
  P A hConnected omega_rel eOmega w p hp
local notation "BU" => HR (baseHom (complexFibreMap C₀ w.embedding))
  (restrictQuot (arithmeticComplexSupportInclusion C₀ w.embedding E)
    (complexLine C₀ w.embedding (SheafOfModules.unit C.X.ringCatSheaf))) 0
local notation "RW" => HR (baseHom (complexFibreMap C₀ w.embedding))
  (restrictQuot (arithmeticComplexSupportInclusion C₀ w.embedding E)
    (complexLine C₀ w.embedding S)) 0

/-- Bilinear, NOT Hermitian: actual local residue coefficient times the
original scalar quotient value, summed over the same split support. -/
def actualRRCanonicalResidueEvaluationPairing : RW →ₗ[ℂ] Module.Dual ℂ BU where
  toFun r :=
    { toFun := fun u => ∑ j : J, rE r j * uE u j
      map_add' := by
        intro u v
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro z u
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring }
  map_add' := by
    intro r s
    ext u
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' := by
    intro z r
    ext u
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply, Finset.mul_sum, mul_assoc]

@[simp] theorem actualRRCanonicalResidueEvaluationPairing_apply (r : RW) (u : BU) :
    actualRRCanonicalResidueEvaluationPairing C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp r u =
      ∑ j : J, rE r j * uE u j := rfl

/-- The retained canonical unit columns, and no replacement denominator. -/
abbrev actualRRCanonicalResidueUnitBasis : Basis (Fin n) ℂ BU :=
  (originalSupportedUnitPointBasis C₀ E w.embedding).reindex jE

/-- Matrix of the actual bilinear residue pairing in exactly the retained
canonical numerator and unit frames. -/
def actualRRCanonicalResiduePairingMatrix : Matrix (Fin n) (Fin n) ℂ :=
  originalPairingMatrix
    (actualRRCanonicalResidueEvaluationPairing C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp)
    b (actualRRCanonicalResidueUnitBasis C hregular hdim hSmooth P A hConnected
      omega_rel eOmega w p hp)

/-- No trace compatibility is assumed here: this is direct multiplication
of the two existing evaluation matrices in their same original support order. -/
theorem actualRRCanonicalResiduePairingMatrix_mul :
    actualRRCanonicalResiduePairingMatrix C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp =
    (actualRRHorizontalCanonicalResidueEvaluationMatrix C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp)ᵀ *
      (actualRRRestrictionUnitMetricMatrix C₀ E w.embedding).reindex jE jE := by
  ext i k
  rw [actualRRCanonicalResiduePairingMatrix, originalPairingMatrix,
    actualRRCanonicalResidueEvaluationPairing_apply]
  rw [← Equiv.sum_comp e]
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, actualRRHorizontalCanonicalResidueEvaluationMatrix,
    actualRRCanonicalResidueEvaluationEquiv_apply,
    actualRRCanonicalResidueUnitBasis, Basis.reindex_apply,
    actualRRRestrictionUnitMetricMatrix, LinearMap.toMatrix_apply,
    Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm,
    actualRRCanonicalResidueUnitIndex, Equiv.trans_symm, Equiv.trans_apply,
    Equiv.apply_symm_apply]

/-- This is the exact terminal R_eta and Q_unit product needed after the
original two-row cancellation.  The unit frame norm is deliberately retained. -/
theorem actualRRCanonicalResiduePairingMatrix_det_norm :
    ‖(actualRRCanonicalResiduePairingMatrix C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp).det‖ =
      ‖(actualRRHorizontalCanonicalResidueEvaluationMatrix C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp).det‖ *
      actualRRRestrictionUnitFrameNorm C₀ E w.embedding := by
  rw [actualRRCanonicalResiduePairingMatrix_mul, Matrix.det_mul,
    Matrix.det_transpose, norm_mul, originalComplexMatrix_norm_det_reindex,
    actualRRRestrictionUnitFrameNorm_eq_det]


/-- Explicit original Koszul exponents are permitted, but an arbitrary
unit-modulus scalar is not an input.  The geometric trace caller must produce
these exponents from its literal cone/column convention. -/
def actualRRCanonicalSignedResidueEvaluationPairing (ε : J → ℕ) :
    RW →ₗ[ℂ] Module.Dual ℂ BU where
  toFun r :=
    { toFun := fun u => ∑ j : J, rE r j * (-1 : ℂ)^(ε j) * uE u j
      map_add' := by
        intro u v
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro z u
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring }
  map_add' := by
    intro r s
    ext u
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' := by
    intro z r
    ext u
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply, Finset.mul_sum, mul_assoc]

@[simp] theorem actualRRCanonicalSignedResidueEvaluationPairing_apply
    (ε : J → ℕ) (r : RW) (u : BU) :
    actualRRCanonicalSignedResidueEvaluationPairing C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp ε r u =
      ∑ j : J, rE r j * (-1 : ℂ)^(ε j) * uE u j := rfl

/-- The same retained numerator and unit bases, with the actually computed
point signs left visible in the matrix. -/
def actualRRCanonicalSignedResiduePairingMatrix (ε : J → ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  originalPairingMatrix
    (actualRRCanonicalSignedResidueEvaluationPairing C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp ε)
    b (actualRRCanonicalResidueUnitBasis C hregular hdim hSmooth P A hConnected
      omega_rel eOmega w p hp)

theorem actualRRCanonicalSignedResiduePairingMatrix_mul (ε : J → ℕ) :
    actualRRCanonicalSignedResiduePairingMatrix C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp ε =
    (actualRRHorizontalCanonicalResidueEvaluationMatrix C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp)ᵀ *
      Matrix.diagonal (fun i : Fin n => (-1 : ℂ)^(ε (e i))) *
      (actualRRRestrictionUnitMetricMatrix C₀ E w.embedding).reindex jE jE := by
  ext i k
  rw [actualRRCanonicalSignedResiduePairingMatrix, originalPairingMatrix,
    actualRRCanonicalSignedResidueEvaluationPairing_apply]
  rw [← Equiv.sum_comp e]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    actualRRHorizontalCanonicalResidueEvaluationMatrix,
    actualRRCanonicalResidueEvaluationEquiv_apply,
    actualRRCanonicalResidueUnitBasis, Basis.reindex_apply,
    actualRRRestrictionUnitMetricMatrix, LinearMap.toMatrix_apply,
    Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm,
    actualRRCanonicalResidueUnitIndex, Equiv.trans_symm, Equiv.trans_apply,
    Equiv.apply_symm_apply]

/-- Every factor is the literal sign (-1)^n, so no additional metric or
unit-modulus assertion is needed to remove the diagonal after taking norms. -/
theorem actualRRCanonicalSignedResiduePairingMatrix_det_norm (ε : J → ℕ) :
    ‖(actualRRCanonicalSignedResiduePairingMatrix C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp ε).det‖ =
      ‖(actualRRHorizontalCanonicalResidueEvaluationMatrix C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp).det‖ *
      actualRRRestrictionUnitFrameNorm C₀ E w.embedding := by
  rw [actualRRCanonicalSignedResiduePairingMatrix_mul, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    norm_mul, norm_mul, norm_prod, originalComplexMatrix_norm_det_reindex,
    actualRRRestrictionUnitFrameNorm_eq_det]
  simp only [norm_pow, norm_neg, norm_one, one_pow, Finset.prod_const_one, mul_one]

end ArithCoh.Faltings.RiemannRochConstruction
