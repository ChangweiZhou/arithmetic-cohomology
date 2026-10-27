import FaltingsRRActualCanonicalResidueRepresentative
import Mathlib.Tactic.FieldSimp

/-! PRIVATE UNCOMPILED SOURCE ASSEMBLY. The actual canonical support
Gram determinant is evaluated on the SAME dfG/fG vectors as the trace argument.
This file does not assert that the trace or integral adjunction scalar equals
that residue determinant. The still-required scalar comparison is separate. -/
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

/-- The genuine dfG/fG vector's coordinate in the already fixed metric. -/
def actualRRHorizontalResidueVectorCoordinate (j : J) : ℂ := c[j] η[j]

theorem actualRRHorizontalResidueVectorCoordinate_norm (j : J) :
    ‖actualRRHorizontalResidueVectorCoordinate C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp j‖ / a[j] = G[j] := by
  have h := actualRRHorizontalCanonicalResidueVector_norm C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp j
  rw [actualRRHorizontalCanonicalResiduePointNorm_coordinate] at h
  exact h

theorem actualRRHorizontalResidueVectorCoordinate_ne_zero (j : J) :
    actualRRHorizontalResidueVectorCoordinate C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp j ≠ 0 := by
  intro hz
  have h := actualRRHorizontalResidueVectorCoordinate_norm C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp j
  rw [hz, norm_zero, zero_div] at h
  exact (ne_of_gt (actualRRHorizontalCanonicalResidueMultiplier_pos C hregular hdim
    hSmooth P A hConnected w p hp j)) h.symm
local notation "z[" j "]" => actualRRHorizontalResidueVectorCoordinate C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp j

/-- The coefficient relative to the literal dfG/fG vector. This vector was
chosen geometrically, not by trace, so no trace value is built into this map. -/
def actualRRHorizontalResidueCoefficient (j : J) :
    GeometricComplexPointFibre (complexLine C₀ w.embedding S)
      (primeHorizontalOriginalPoint C₀ E w.embedding j).val ≃ₗ[ℂ] ℂ :=
  (c[j]).trans (LinearEquiv.smulOfNeZero ℂ ℂ (z[j])⁻¹
    (inv_ne_zero (actualRRHorizontalResidueVectorCoordinate_ne_zero C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp j)))

@[simp] theorem actualRRHorizontalResidueCoefficient_apply (j : J) (v) :
    actualRRHorizontalResidueCoefficient C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp j v = c[j] v / z[j] := by
  simp only [actualRRHorizontalResidueCoefficient, LinearEquiv.trans_apply,
    LinearEquiv.smulOfNeZero_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

@[simp] theorem actualRRHorizontalResidueCoefficient_vector (j : J) :
    actualRRHorizontalResidueCoefficient C hregular hdim hSmooth P A hConnected
      omega_rel eOmega hcanonical w p hp j η[j] = 1 := by
  rw [actualRRHorizontalResidueCoefficient_apply]
  exact div_self (actualRRHorizontalResidueVectorCoordinate_ne_zero C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp j)

/-- The original canonical numerator basis, evaluated in the genuine local
residue vectors, in precisely the row order used by the metric matrix. -/
def actualRRHorizontalCanonicalResidueEvaluationMatrix : Matrix (Fin n) (Fin n) ℂ := fun i k =>
  actualRRHorizontalResidueCoefficient C hregular hdim hSmooth P A hConnected
    omega_rel eOmega hcanonical w p hp (e i)
      (actualRRRestrictionPointEvaluation C₀ E w.embedding S (e i) (b k))

private theorem actualRRHorizontalCanonicalResidueMetricMatrix_diagonal :
    actualRRHorizontalCanonicalResidueMetricMatrix C hregular hdim hSmooth
      w (P w) (A w) (hConnected w) p hp omega_rel eOmega =
      Matrix.diagonal (fun i : Fin n => z[e i] / (a[e i] : ℂ)) *
        actualRRHorizontalCanonicalResidueEvaluationMatrix C hregular hdim hSmooth
          P A hConnected omega_rel eOmega hcanonical w p hp := by
  ext i k
  simp only [actualRRHorizontalCanonicalResidueMetricMatrix,
    actualRRSupportFrameMetricMatrix_apply, Matrix.diagonal_mul,
    actualRRHorizontalCanonicalResidueEvaluationMatrix,
    actualRRHorizontalResidueCoefficient_apply]
  field_simp [actualRRHorizontalResidueVectorCoordinate_ne_zero C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp (e i)]

/-- The full actual numerator determinant norm, retaining the V^(-2)
correction. The only unfilled scalar attachment is c = det of the original
residue pairing, handled by the original S6/insertion comparison owner. -/
theorem actualRRHorizontalCanonicalResidueFrameNorm_eq_residueDet :
    actualRRHorizontalCanonicalResidueFrameNorm C hregular hdim hSmooth
      w (P w) (A w) (hConnected w) p hp omega_rel eOmega =
      (actualRRUnitOrderedGreenFactor C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
        (primeHorizontalOrderedPoints C₀ E w.embedding))⁻¹ ^ 2 *
      ‖(actualRRHorizontalCanonicalResidueEvaluationMatrix C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp).det‖ := by
  rw [actualRRHorizontalCanonicalResidueFrameNorm_eq_det,
    actualRRHorizontalCanonicalResidueMetricMatrix_diagonal,
    Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
  have hi (i : Fin n) : ‖z[e i] / (a[e i] : ℂ)‖ = G[e i] := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha[e i])]
    exact actualRRHorizontalResidueVectorCoordinate_norm C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp (e i)
  simp_rw [hi]
  rw [Equiv.prod_comp e, actualRRHorizontalCanonicalResidueMultiplier_prod]

end ArithCoh.Faltings.RiemannRochConstruction
