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
      rw [TensorProduct.smul_tmul', map_smul]
      rfl
    _ = b (x ⊗ₜ[ℂ] y) := by rw [← hx]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

private theorem actualRRPointDatum_ext {σ : K →+* ℂ} {N : C.X.Modules}
    {q : ComplexRationalPoint C σ} {a b : (invDatum% ActualRRPointGreenDatum) C σ N q}
    (hc : a.coordinate = b.coordinate) (hw : a.coefficient = b.coefficient) : a = b := by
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
  { coordinate :=
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        ((Scheme.Modules.pullback q.val).mapIso
          ((Scheme.Modules.pullback (complexFibreι C σ)).mapIso e))).toLinearEquiv).trans
        (d q).coordinate
    coefficient := (d q).coefficient
    coefficient_pos := (d q).coefficient_pos }

private theorem actualRRArithmeticTensorFibreEquiv_independent
    (σ : K →+* ℂ) (q : ComplexRationalPoint C σ)
    (M N : C.X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM eM' : GeometricComplexPointFibre
      ((Scheme.Modules.pullback (complexFibreι C σ)).obj M) q.val ≃ₗ[ℂ] ℂ)
    (eN eN' : GeometricComplexPointFibre
      ((Scheme.Modules.pullback (complexFibreι C σ)).obj N) q.val ≃ₗ[ℂ] ℂ) :
    (invTensor% actualRRArithmeticTensorFibreEquiv) C σ q M N hM hN eM eN =
      (invTensor% actualRRArithmeticTensorFibreEquiv) C σ q M N hM hN eM' eN' := by
  simp only [invTensor% actualRRArithmeticTensorFibreEquiv,
    invScalar% actualRRLiteralTensorPointCoordinates_receiver,
    LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.trans_refl]
  congr 1
  exact specGammaTensorIso_independent _ _ eM eM' eN eN'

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
  let b := (invTensor% actualRRPrimePointEvaluation) C σ q hregular hdim p d.coordinate eQ
  have hforced := actualRRForcedInverseCoordinate d.coordinate b
  have hind := actualRRArithmeticTensorFibreEquiv_independent C σ q I Q hI hQ
    d.coordinate d.coordinate
    ((invTensor% actualRRPrimePositivePointCoordinates) C σ q hregular hdim p d.coordinate) eQ
  apply actualRRPointDatum_ext C
  · change (invTensor% actualRRArithmeticTensorPointCoordinates) C σ q I Q hI hQ
      d.coordinate ((invTensor% actualRRPrimePositivePointCoordinates)
        C σ q hregular hdim p d.coordinate) = _
    have hcoord : (invTensor% actualRRArithmeticTensorPointCoordinates) C σ q I Q hI hQ
        d.coordinate ((invTensor% actualRRPrimePositivePointCoordinates)
          C σ q hregular hdim p d.coordinate) =
      ((invTensor% actualRRArithmeticTensorFibreEquiv) C σ q I Q hI hQ
        d.coordinate ((invTensor% actualRRPrimePositivePointCoordinates)
          C σ q hregular hdim p d.coordinate)).trans
      ((TensorProduct.congr d.coordinate ((invTensor% actualRRPrimePositivePointCoordinates)
        C σ q hregular hdim p d.coordinate)).trans (TensorProduct.lid ℂ ℂ)) := by
      simp only [invTensor% actualRRArithmeticTensorFibreEquiv,
        LinearEquiv.trans_assoc, LinearEquiv.symm_trans_self, LinearEquiv.trans_refl]
    rw [hcoord, hind]
    change ((invTensor% actualRRArithmeticTensorFibreEquiv) C σ q I Q hI hQ
      d.coordinate eQ).trans
      ((TensorProduct.congr d.coordinate ((TensorProduct.lid ℂ _).symm.trans
        ((TensorProduct.congr d.coordinate.symm (LinearEquiv.refl ℂ _)).trans b))).trans
          (TensorProduct.lid ℂ ℂ)) = _
    rw [hforced]
    simp only [b, invTensor% actualRRPrimePointEvaluation,
      LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.trans_refl,
      actualRRDatumPullback, invDatum% actualRRUnitPointGreenDatum,
      Functor.mapIso_trans, Category.assoc]
  · change d.coefficient * d.coefficient⁻¹ = 1
    exact mul_inv_cancel₀ (ne_of_gt d.coefficient_pos)
end ArithCoh.Faltings.RiemannRochConstruction
