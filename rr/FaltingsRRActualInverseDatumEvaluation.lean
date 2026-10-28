import FaltingsRRHorizontalDatumRestrictionDegree
import FaltingsRRActualSignedFibreTensorMaps

/-! SOURCE ONLY / UNCOMPILED. The forced positive datum is genuinely dual
under the ORIGINAL negative-positive evaluation. This is a coordinate identity,
not a supplied metric equality. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.ClosedImmersion ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct
local macro "invDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "invTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "invScalar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "invLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
local notation "dCoord" => (invDatum% ActualRRPointGreenDatum.coordinate)
local notation "dCoeff" => (invDatum% ActualRRPointGreenDatum.coefficient)
local notation "dCoeffPos" => (invDatum% ActualRRPointGreenDatum.coefficient_pos)
local notation "dMk" => (invDatum% ActualRRPointGreenDatum.mk)

/-- In dimension one, evaluating on the coordinate-one first vector forces
the second coordinate and recovers the entire original pairing. -/
private theorem actualRRForcedInverseCoordinate
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] ℂ) (b : (V ⊗[ℂ] W) ≃ₗ[ℂ] ℂ) :
    (TensorProduct.congr e
      ((TensorProduct.lid ℂ W).symm.trans
        ((TensorProduct.congr e.symm (LinearEquiv.refl ℂ W)).trans b))).trans
      (TensorProduct.lid ℂ ℂ) = b := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  have hx : x = e x • e.symm 1 := by
    apply e.injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  change e x * b (e.symm 1 ⊗ₜ[ℂ] y) = b (x ⊗ₜ[ℂ] y)
  calc
    e x * b (e.symm 1 ⊗ₜ[ℂ] y) = b ((e x • e.symm 1) ⊗ₜ[ℂ] y) := by
      rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
    _ = b (x ⊗ₜ[ℂ] y) := by rw [← hx]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

private theorem actualRRPointDatum_ext {σ : K →+* ℂ} {N : C.X.Modules}
    {q : ComplexRationalPoint C σ} {a b : (invDatum% ActualRRPointGreenDatum) C σ N q}
    (hc : dCoord a = dCoord b) (hw : dCoeff a = dCoeff b) : a = b := by
  cases a
  cases b
  cases hc
  cases hw
  rfl

/-- Literal transport of a computed datum through an arithmetic sheaf iso.
It composes the actual two pullbacks and Γ, without an isometry argument. -/
def actualRRDatumPullback {N N' : C.X.Modules} (e : N ≅ N') (σ : K →+* ℂ)
    (d : ∀ q : ComplexRationalPoint C σ, (invDatum% ActualRRPointGreenDatum) C σ N' q)
    (q : ComplexRationalPoint C σ) : (invDatum% ActualRRPointGreenDatum) C σ N q :=
  dMk
    ((((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        ((Scheme.Modules.pullback q.val).mapIso
          ((Scheme.Modules.pullback (complexFibreι C σ)).mapIso e))).toLinearEquiv).trans
        (dCoord (d q)))
    (dCoeff (d q)) (dCoeffPos (d q))

private theorem actualRRTransTransSymm_cancel {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (e : X ≃ₗ[ℂ] Y) (s : Y ≃ₗ[ℂ] Z) : (e.trans s).trans s.symm = e := by
  ext x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

private theorem actualRRTransSymmTrans_cancel {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (e : X ≃ₗ[ℂ] Z) (s : Y ≃ₗ[ℂ] Z) : (e.trans s.symm).trans s = e := by
  ext x
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

private theorem actualRRTransSymmTrans_cancel' {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (e : X ≃ₗ[ℂ] Y) (s : X ≃ₗ[ℂ] Z) : e.trans (e.symm.trans s) = s := by
  ext x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

private theorem actualRRArithmeticTensorFibreEquiv_independent
    (σ : K →+* ℂ) (q : ComplexRationalPoint C σ)
    (M N : C.X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM eM' : GeometricComplexPointFibre
      ((Scheme.Modules.pullback (complexFibreι C σ)).obj M) q.val ≃ₗ[ℂ] ℂ)
    (eN eN' : GeometricComplexPointFibre
      ((Scheme.Modules.pullback (complexFibreι C σ)).obj N) q.val ≃ₗ[ℂ] ℂ) :
    (invTensor% actualRRArithmeticTensorFibreEquiv) C σ q M N hM hN eM eN =
      (invTensor% actualRRArithmeticTensorFibreEquiv) C σ q M N hM hN eM' eN' := by
  simp only [(invTensor% actualRRArithmeticTensorFibreEquiv.eq_1),
    (invScalar% actualRRLiteralTensorPointCoordinates_receiver.eq_1)]
  rw [actualRRTransTransSymm_cancel, actualRRTransTransSymm_cancel]
  haveI := (invScalar% actualRRLocallyRankOneCounit_receiver)
    ((Scheme.Modules.pullback q.val).obj ((Scheme.Modules.pullback (complexFibreι C σ)).obj M))
    (pullback_locallyRankOne q.val _ (pullback_locallyRankOne (complexFibreι C σ) M hM))
  haveI := (invScalar% actualRRLocallyRankOneCounit_receiver)
    ((Scheme.Modules.pullback q.val).obj ((Scheme.Modules.pullback (complexFibreι C σ)).obj N))
    (pullback_locallyRankOne q.val _ (pullback_locallyRankOne (complexFibreι C σ) N hN))
  congr 2
  apply specGammaTensorIso_independent

variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (p : (invLines% actualRRPrime) C)
local notation "I" => (invLines% actualRRPrimeNegative) C p
local notation "Q" => (invLines% actualRRPrimePositive) C hregular hdim p
local notation "hI" => (invLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "hQ" => (invLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p

/-- The stored reciprocal coefficient and the forced original inverse
coordinate together equal pullback of the actual unit datum through the
actual original evaluation. No new norm or scalar is chosen. -/
theorem actualRRPrimeInverseDatum_evaluation (q : ComplexRationalPoint C σ) :
    (invDatum% actualRRTensorPointGreenDatum) C σ I Q hI hQ q
      ((invDatum% actualRRPrimeNegativePointGreenDatum)
        C hregular hdim σ hSmooth P A hConnected p q)
      ((invDatum% actualRRPrimePositivePointGreenDatum)
        C hregular hdim σ hSmooth P A hConnected p q) =
    actualRRDatumPullback C ((invLines% actualRRPrimeNegativePositiveIso) C hregular hdim p)
      σ ((invDatum% actualRRUnitPointGreenDatum) C σ) q := by
  let d := (invDatum% actualRRPrimeNegativePointGreenDatum)
    C hregular hdim σ hSmooth P A hConnected p q
  let eQ := Classical.choice (geometricFibre_nonempty_linearEquiv
    ((Scheme.Modules.pullback (complexFibreι C σ)).obj Q)
    (pullback_locallyRankOne (complexFibreι C σ) Q hQ) q.val)
  let b := (invTensor% actualRRPrimePointEvaluation) C σ q hregular hdim p (dCoord d) eQ
  have hforced := actualRRForcedInverseCoordinate (dCoord d) b
  have hind := actualRRArithmeticTensorFibreEquiv_independent C σ q I Q hI hQ
    (dCoord d) (dCoord d)
    ((invTensor% actualRRPrimePositivePointCoordinates) C σ q hregular hdim p (dCoord d)) eQ
  apply actualRRPointDatum_ext C
  · change (invTensor% actualRRArithmeticTensorPointCoordinates) C σ q I Q hI hQ
      (dCoord d) ((invTensor% actualRRPrimePositivePointCoordinates)
        C σ q hregular hdim p (dCoord d)) = _
    have hcoord : (invTensor% actualRRArithmeticTensorPointCoordinates) C σ q I Q hI hQ
        (dCoord d) ((invTensor% actualRRPrimePositivePointCoordinates)
          C σ q hregular hdim p (dCoord d)) =
      ((invTensor% actualRRArithmeticTensorFibreEquiv) C σ q I Q hI hQ
        (dCoord d) ((invTensor% actualRRPrimePositivePointCoordinates)
          C σ q hregular hdim p (dCoord d))).trans
      ((TensorProduct.congr (dCoord d) ((invTensor% actualRRPrimePositivePointCoordinates)
        C σ q hregular hdim p (dCoord d))).trans (TensorProduct.lid ℂ ℂ)) := by
      rw [(invTensor% actualRRArithmeticTensorFibreEquiv.eq_1), actualRRTransSymmTrans_cancel,
        (invTensor% actualRRArithmeticTensorPointCoordinates.eq_1)]
    rw [hcoord, hind]
    change ((invTensor% actualRRArithmeticTensorFibreEquiv) C σ q I Q hI hQ
      (dCoord d) eQ).trans
      ((TensorProduct.congr (dCoord d) ((TensorProduct.lid ℂ _).symm.trans
        ((TensorProduct.congr (dCoord d).symm (LinearEquiv.refl ℂ _)).trans b))).trans
          (TensorProduct.lid ℂ ℂ)) = _
    rw [hforced]
    simp only [b, (invTensor% actualRRPrimePointEvaluation.eq_1),
      actualRRDatumPullback, (invDatum% actualRRUnitPointGreenDatum.eq_1),
      Functor.mapIso_trans]
    rw [actualRRTransSymmTrans_cancel']
    simp only [Iso.trans_assoc]
    rfl
  · change (dCoeff d) * (dCoeff d)⁻¹ = 1
    exact mul_inv_cancel₀ (ne_of_gt (dCoeffPos d))
end ArithCoh.Faltings.RiemannRochConstruction
