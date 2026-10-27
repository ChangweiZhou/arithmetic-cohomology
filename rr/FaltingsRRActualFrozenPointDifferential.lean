import FaltingsRRActualFrozenPointEquationChangeAt
import RequestProject.RelativeCanonical.ExteriorFrameTransition
import Mathlib.RingTheory.Kaehler.Basic

/-! SOURCE ONLY / UNCOMPILED. Differentiate the ACTUAL point-equation
matrix at the SAME point. Derivatives of the matrix coefficients vanish only
because the original linear point equations lie in the actual maximal ideal.
The resulting determinant is exactly the one in the Ext generator comparison. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "greenResidueLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedSupportCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResiduePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
local macro "frozenDiffPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData32
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (greenResidueLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (greenResidueLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (greenResidueLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "I" => (greenResidueLines% actualRRPrimeNegative) C₀ p
local notation "Pp" => (greenResidueLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (greenResidueLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "dI[" q "]" => (greenResidueDatum% actualRRPrimeNegativePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "dP[" q "]" => (greenResidueDatum% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "q[" j "]" => (greenResidueOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j


variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((greenResidueLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "dG" => (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
  (hConnected := hConnected)
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local instance frozenGreenEmbeddingClosed : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local notation "xj" => (q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
variable (k : C.regularImmersion.ι)
  (hk : complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) ((q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
variable (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))


local notation "B" => (Pσ).presheaf.stalk (iσ xj)
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "t" => actualRRFrozenGreenAmbientStalkLift
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW
local notation "tG" => actualRRFrozenGreenEquationGerm
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW


local notation "F" => actualRRFrozenAppendedStalkEquationsAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW
local notation "l" => actualRRFrozenPointLinearFamily C hregular hdim w p hp j


attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

/-- The actual polynomial-chart germ, at the SAME original point. -/
def actualRRFrozenPointChartStalkMap : MvPolynomial (Fin C.dimension) ℂ →+* B := by
  simpa only [frozenDiffPoint% originalPointAmbientStalk,
    frozenDiffPoint% originalAmbientPoint,frozenDiffPoint% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply] using
    ((frozenDiffPoint% originalPointStalkScalar) C E w.embedding
      (actualRRFrozenOriginalPointIndex C hregular hdim w p hp j))

/-- This is the actual complex algebra supplied by the original polynomial
chart and its germ. No independent scalar action is an input. -/
def actualRRFrozenAmbientComplexAlgebra : Algebra ℂ B :=
  ((actualRRFrozenPointChartStalkMap C hregular hdim w p hp j).comp MvPolynomial.C).toAlgebra

local instance : Algebra ℂ B := actualRRFrozenAmbientComplexAlgebra C hregular hdim w p hp j
local notation "m" => IsLocalRing.maximalIdeal B
local notation "R" => B ⧸ m
local notation "V" => R ⊗[B] KaehlerDifferential ℂ B

/-- Actual ambient differential specialized to the SAME residue field. -/
def actualRRFrozenPointAmbientDifferential (z : B) : V :=
  (1 : R) ⊗ₜ[B] KaehlerDifferential.D ℂ B z

local notation "dp" => actualRRFrozenPointAmbientDifferential C hregular hdim w p hp j
local notation "A[" hW "]" => actualRRFrozenPointEquationMatrixAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW

/-- The coefficient derivative terms vanish in the actual point quotient,
not in the ambient ring. This is the exact first-jet matrix equation. -/
theorem actualRRFrozenPointAmbientDifferential_matrix (hW : IsAffineOpen W)
    (a : Fin (C.codimension+1)) :
    dp (F a) = ∑ d, Ideal.Quotient.mk m (A[hW] a d) • dp (l d) := by
  rw [actualRRFrozenPointEquationMatrixAt_spec]
  simp only [actualRRFrozenPointAmbientDifferential,map_sum,TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hl : Ideal.Quotient.mk m (l d) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← actualRRFrozenPointLinearFamily_ideal C hregular hdim w p hp j]
    exact Ideal.subset_span ⟨d,rfl⟩
  rw [Derivation.leibniz,TensorProduct.tmul_add]
  calc
    (1 : R) ⊗ₜ[B] (A[hW] a d • KaehlerDifferential.D ℂ B (l d)) +
        (1 : R) ⊗ₜ[B] (l d • KaehlerDifferential.D ℂ B (A[hW] a d)) =
      Ideal.Quotient.mk m (A[hW] a d) •
          ((1 : R) ⊗ₜ[B] KaehlerDifferential.D ℂ B (l d)) +
        Ideal.Quotient.mk m (l d) •
          ((1 : R) ⊗ₜ[B] KaehlerDifferential.D ℂ B (A[hW] a d)) := by
      congr 1 <;> rw [← TensorProduct.smul_tmul,TensorProduct.smul_tmul'] <;>
        simp only [Algebra.smul_def,mul_one]
    _ = _ := by rw [hl,zero_smul,add_zero]

/-- The exact ordered wedge change. Its coefficient is the SAME det A as
in actualRRFrozenPointExtGenerator_changeAt, with no hidden transpose sign. -/
theorem actualRRFrozenPointAmbientDifferential_wedge (hW : IsAffineOpen W) :
    exteriorPower.ιMulti R (C.codimension+1) (fun a => dp (F a)) =
      Ideal.Quotient.mk m (A[hW]).det •
        exteriorPower.ιMulti R (C.codimension+1) (fun a => dp (l a)) := by
  let e := Pi.basisFun R (Fin (C.codimension+1))
  let v : (Fin (C.codimension+1) → R) →ₗ[R] V :=
    e.constr R (fun a => dp (l a))
  let M : Matrix (Fin (C.codimension+1)) (Fin (C.codimension+1)) R :=
    (A[hW]).map (Ideal.Quotient.mk m)
  have hrow (a : Fin (C.codimension+1)) : v (M a) = dp (F a) := by
    rw [actualRRFrozenPointAmbientDifferential_matrix]
    exact e.constr_apply R _ _
  have he (a : Fin (C.codimension+1)) : v (e a) = dp (l a) :=
    e.constr_basis R _ a
  have hw : exteriorPower.ιMulti R (C.codimension+1) M =
      M.det • exteriorPower.ιMulti R (C.codimension+1) e := by
    apply (determinantFrame e).injective
    rw [map_smul,determinantFrame_ιMulti,determinantFrame_ιMulti_self,
      smul_eq_mul,mul_one]
    exact Pi.basisFun_det_apply M
  have hp := congrArg (exteriorPower.map (C.codimension+1) v) hw
  simpa only [exteriorPower.map_apply_ιMulti,map_smul,Function.comp_def,hrow,he,
    M,RingHom.map_det] using hp

/-- The last slot is the genuine frozen lift, not an independently selected
local parameter. The old slots are precisely η's original atlas equations. -/
theorem actualRRFrozenPointAmbientDifferential_snoc_wedge (hW : IsAffineOpen W) :
    exteriorPower.ιMulti R (C.codimension+1)
      (Fin.snoc (fun a => dp (f a)) (dp t)) =
      Ideal.Quotient.mk m (A[hW]).det •
        exteriorPower.ιMulti R (C.codimension+1) (fun a => dp (l a)) := by
  have hfn : (fun a => dp (F a)) = Fin.snoc (fun a => dp (f a)) (dp t) := by
    ext a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp [actualRRFrozenAppendedStalkEquationsAt]
  rw [← hfn]
  exact actualRRFrozenPointAmbientDifferential_wedge
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW

end ArithCoh.Faltings.RiemannRochConstruction
