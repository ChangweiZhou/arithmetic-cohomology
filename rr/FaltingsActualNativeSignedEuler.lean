import FaltingsOriginalSupportedQuotientRank
import FaltingsRRActualPrimePositiveCancellation
import FaltingsRRVerticalGenericOriginalIso
import FaltingsRRVerticalNativePositiveTwistIso
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! SOURCE ONLY / UNCOMPILED. Narrow native rank application importing the
already checked original signed O(D), not rebuilding it. The independent
horizontal geometric prime degree is the original unit-H0 determinant rank.
The basis expression below is copied from the actual geometric degree fragment;
only its proof-valued finiteness instance is supplied by the compatible original
supported-unit owner. No degree-through-Euler definition, metric premise,
connecting-map comparison, or normalized S6 closure is used. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.Geom ArithCoh.SerreLambda
open scoped Classical TensorProduct BigOperators
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

private abbrev actualRRHorizontalUnitH0 (p : (actualLines% actualRRPrime) C) :=
  HR (baseHom ((actualLines% actualRRPrimeImmersion) C p ≫ C.f))
    (SheafOfModules.unit ((actualLines% actualRRPrimeClosure) C p).ringCatSheaf) 0

private def actualRRHorizontalUnitDetData
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥) :
    IntegralDeterminantData (𝓞 K) K (actualRRHorizontalUnitH0 C p) := by
  letI : Module.Finite (𝓞 K) (actualRRHorizontalUnitH0 C p) := by
    exact originalSupportedUnitH0_finite C
      ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp)
  exact IntegralDeterminantData.ofBasis (𝓞 K) K (actualRRHorizontalUnitH0 C p)
    ((canBasis (𝓞 K) K (actualRRHorizontalUnitH0 C p)).reindex (Fintype.equivFin _))

/-- The generic degree is the rank of the actual horizontal structure
sheaf H0, as recorded by its original generic determinant basis. Vertically
the original prime has no generic component, so the degree is zero. -/
private def actualRRPrimeGenericDegree (p : (actualLines% actualRRPrime) C) : ℝ :=
  if hp : (C.f p.1).asIdeal = ⊥ then
    ((actualRRHorizontalUnitDetData C hregular hdim p hp).rank : ℝ)
  else 0

private theorem actualRRPrimeGenericDegree_horizontal
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥) :
    actualRRPrimeGenericDegree C hregular hdim p =
      ((actualRRHorizontalUnitDetData C hregular hdim p hp).rank : ℝ) := by
  simp only [actualRRPrimeGenericDegree, dif_pos hp]

private theorem actualRRPrimeGenericDegree_vertical
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥) :
    actualRRPrimeGenericDegree C hregular hdim p = 0 := by
  simp only [actualRRPrimeGenericDegree, dif_neg hp]


/-- The fixed geometric prime-degree determinant and the native insertion
unit determinant have literally the same original unit H0 carrier. We compare
ranks, not integral lattices and not arbitrary choices of frames. -/
private theorem actualRRHorizontalUnitDetData_rank_eq_original
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥) :
    (actualRRHorizontalUnitDetData C hregular hdim p hp).rank =
      (originalSupportedUnitDetData C
        ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp)).rank := by
  have hActual := Module.finrank_eq_card_basis
    (actualRRHorizontalUnitDetData C hregular hdim p hp).basis
  have hOriginal := Module.finrank_eq_card_basis
    (originalSupportedUnitDetData C
      ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp)).basis
  simp only [Fintype.card_fin] at hActual hOriginal
  exact hActual.symm.trans hOriginal

/-- Identification with the independently fixed geometric prime degree.
This does not define generic degree through Euler characteristic. -/
private theorem actualRRPrimeGenericDegree_eq_original_unitRank
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥) :
    actualRRPrimeGenericDegree C hregular hdim p =
      ((originalSupportedUnitDetData C
        ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp)).rank : ℝ) := by
  rw [actualRRPrimeGenericDegree_horizontal C hregular hdim p hp,
    actualRRHorizontalUnitDetData_rank_eq_original C hregular hdim p hp]

/-- Native five-term Euler step with exactly that geometric degree. -/
private theorem actualRRHorizontalInsertionEulerRank
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ((originalHRRank C N 0 : ℝ) - originalHRRank C N 1) -
      ((originalHRRank C (twistDown ((actualLines% actualRRPrimeImmersion) C p) N) 0 : ℝ) -
        originalHRRank C (twistDown ((actualLines% actualRRPrimeImmersion) C p) N) 1) =
      actualRRPrimeGenericDegree C hregular hdim p := by
  rw [actualRRPrimeGenericDegree_eq_original_unitRank C hregular hdim p hp]
  exact originalInsertionEulerRank_unitDegree C
    ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp) N hN

open ArithCoh.DRR.HorizontalIteration
open scoped TensorProduct BigOperators
local macro "actualNativeCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualNativeVertical%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRVerticalGenericOriginalIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

private abbrev actualRRNativeEuler (N : C.X.Modules) : ℝ :=
  (originalHRRank C N 0 : ℝ) - originalHRRank C N 1

private theorem actualRRNativeEuler_iso {A B : C.X.Modules} (e : A ≅ B) :
    actualRRNativeEuler C A = actualRRNativeEuler C B := by
  have hr (q : ℕ) : originalHRRank C A q = originalHRRank C B q :=
    (LinearEquiv.baseChange (𝓞 K) K _ _
      (ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom C.f) e q)).finrank_eq
  change (originalHRRank C A 0 : ℝ) - originalHRRank C A 1 =
    (originalHRRank C B 0 : ℝ) - originalHRRank C B 1
  rw [hr 0, hr 1]

/-- Positive insertion on the literal actual O(p), for every original N. -/
private theorem actualRRNativeEuler_positive
    (p : (actualLines% actualRRPrime) C) (N : C.X.Modules) (hN : LocallyRankOne N) :
    actualRRNativeEuler C (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p) N) =
      actualRRNativeEuler C N + actualRRPrimeGenericDegree C hregular hdim p := by
  by_cases hp : (C.f p.1).asIdeal = ⊥
  · let P := (actualLines% actualRRPrimePositive) C hregular hdim p
    have hP : LocallyRankOne P := (actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
    have hs := actualRRHorizontalInsertionEulerRank C hregular hdim p hp
      (sheafTensor P N) (sheafTensor_locallyRankOne P N hP hN)
    have hc := actualRRNativeEuler_iso C
      ((actualNativeCancel% actualRRPositiveCancellation) C hregular hdim p N hN)
    change actualRRNativeEuler C (sheafTensor P N) -
      actualRRNativeEuler C (twistDown ((actualLines% actualRRPrimeImmersion) C p)
        (sheafTensor P N)) = actualRRPrimeGenericDegree C hregular hdim p at hs
    rw [hc] at hs
    linarith only [hs]
  · let v := (actualLines% actualRRVerticalPlace) C p hp
    let hx := (actualLines% actualRRVerticalPlace_image) C p hp
    let M := originalRegularModel_verticalPositiveTwist C hregular hdim p v hx N hN
    have h0 : originalHRRank C N 0 = originalHRRank C M 0 := by
      simpa only [Fin.val_zero] using
        (actualNativeVertical% verticalOriginalGenericRank)
          C hregular hdim p v hx N hN (0 : Fin 2)
    have h1 : originalHRRank C N 1 = originalHRRank C M 1 := by
      simpa only [Fin.val_one] using
        (actualNativeVertical% verticalOriginalGenericRank)
          C hregular hdim p v hx N hN (1 : Fin 2)
    have hr : actualRRNativeEuler C N = actualRRNativeEuler C M := by
      change (originalHRRank C N 0 : ℝ) - originalHRRank C N 1 =
        (originalHRRank C M 0 : ℝ) - originalHRRank C M 1
      rw [h0, h1]
    have he := actualRRNativeEuler_iso C
      (verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN)
    change actualRRNativeEuler C M =
      actualRRNativeEuler C (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p) N) at he
    rw [actualRRPrimeGenericDegree_vertical C hregular hdim p hp, add_zero]
    exact he.symm.trans hr.symm

/-- Negative insertion follows from the SAME fixed inverse tensor identity.
Only ranks are transported, so no new normalized metric map is claimed. -/
private theorem actualRRNativeEuler_negative
    (p : (actualLines% actualRRPrime) C) (N : C.X.Modules) (hN : LocallyRankOne N) :
    actualRRNativeEuler C (sheafTensor ((actualLines% actualRRPrimeNegative) C p) N) =
      actualRRNativeEuler C N - actualRRPrimeGenericDegree C hregular hdim p := by
  let I := (actualLines% actualRRPrimeNegative) C p
  let P := (actualLines% actualRRPrimePositive) C hregular hdim p
  have hI : LocallyRankOne I := (actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
  have hP : LocallyRankOne P := (actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
  let e : sheafTensor P (sheafTensor I N) ≅ N :=
    (tensorAssocLineIso P I N hP hI hN).symm ≪≫
      sheafTensorIso (tensorCommLineIso P I hP hI ≪≫
        (actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p) (Iso.refl N) ≪≫
      sheafTensorLeftUnitIso N
  have hs := actualRRNativeEuler_positive C hregular hdim p
    (sheafTensor I N) (sheafTensor_locallyRankOne I N hI hN)
  have he := actualRRNativeEuler_iso C e
  change actualRRNativeEuler C (sheafTensor P (sheafTensor I N)) =
    actualRRNativeEuler C (sheafTensor I N) +
      actualRRPrimeGenericDegree C hregular hdim p at hs
  rw [he] at hs
  linarith only [hs]

/-- The actual signed power, tensored with an arbitrary original tail. -/
private theorem actualRRNativeEuler_powerTensor
    (p : (actualLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    actualRRNativeEuler C
      (sheafTensor ((actualLines% actualRRPrimePower) C hregular hdim p positive n) N) =
      actualRRNativeEuler C N +
        (if positive then (n : ℝ) else -(n : ℝ)) *
          actualRRPrimeGenericDegree C hregular hdim p := by
  induction n with
  | zero =>
      change actualRRNativeEuler C (sheafTensor (SheafOfModules.unit C.X.ringCatSheaf) N) =
        actualRRNativeEuler C N +
          (if positive then ((0 : ℕ) : ℝ) else -((0 : ℕ) : ℝ)) * actualRRPrimeGenericDegree C hregular hdim p
      simpa only [Nat.cast_zero, neg_zero, ite_self, zero_mul, add_zero] using
        actualRRNativeEuler_iso C (sheafTensorLeftUnitIso N)
  | succ n ih =>
      let A := if positive then (actualLines% actualRRPrimePositive) C hregular hdim p
        else (actualLines% actualRRPrimeNegative) C p
      let B := (actualLines% actualRRPrimePower) C hregular hdim p positive n
      have hA : LocallyRankOne A := by
        cases positive
        · exact (actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
        · exact (actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
      have hB : LocallyRankOne B :=
        (actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n
      have he := actualRRNativeEuler_iso C (tensorAssocLineIso A B N hA hB hN)
      change actualRRNativeEuler C (sheafTensor (sheafTensor A B) N) = _
      rw [he]
      cases positive
      · have hs := actualRRNativeEuler_negative C hregular hdim p
          (sheafTensor B N) (sheafTensor_locallyRankOne B N hB hN)
        change actualRRNativeEuler C (sheafTensor ((actualLines% actualRRPrimeNegative) C p)
          (sheafTensor B N)) = _
        rw [hs, ih]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · have hs := actualRRNativeEuler_positive C hregular hdim p
          (sheafTensor B N) (sheafTensor_locallyRankOne B N hB hN)
        change actualRRNativeEuler C
          (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p) (sheafTensor B N)) = _
        rw [hs, ih]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring

private theorem actualRRNativeEuler_integerTensor
    (p : (actualLines% actualRRPrime) C) (z : ℤ) (N : C.X.Modules) (hN : LocallyRankOne N) :
    actualRRNativeEuler C
      (sheafTensor ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z) N) =
      actualRRNativeEuler C N + (z : ℝ) * actualRRPrimeGenericDegree C hregular hdim p := by
  cases z with
  | ofNat n => exact actualRRNativeEuler_powerTensor C hregular hdim p true n N hN
  | negSucc n =>
      change actualRRNativeEuler C
        (sheafTensor ((actualLines% actualRRPrimePower) C hregular hdim p false (n + 1)) N) =
          actualRRNativeEuler C N + ((Int.negSucc n : ℤ) : ℝ) *
            actualRRPrimeGenericDegree C hregular hdim p
      simpa only [Bool.false_eq_true, ↓reduceIte, Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using
        actualRRNativeEuler_powerTensor C hregular hdim p false (n + 1) N hN

private theorem actualRRNativeEuler_finiteList
    (d : (actualLines% actualRRPrime) C →₀ ℤ) (ps : List ((actualLines% actualRRPrime) C)) :
    actualRRNativeEuler C ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps) =
      actualRRNativeEuler C (SheafOfModules.unit C.X.ringCatSheaf) +
        (ps.map (fun p => (d p : ℝ) * actualRRPrimeGenericDegree C hregular hdim p)).sum := by
  induction ps with
  | nil =>
      change actualRRNativeEuler C (SheafOfModules.unit C.X.ringCatSheaf) =
        actualRRNativeEuler C (SheafOfModules.unit C.X.ringCatSheaf) + 0
      exact (add_zero _).symm
  | cons p ps ih =>
      change actualRRNativeEuler C
        (sheafTensor ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p (d p))
          ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps)) = _
      rw [actualRRNativeEuler_integerTensor C hregular hdim p (d p) _
        ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps), ih]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- The actual finite support, with its independently fixed geometric degree
summands. The final finiteGenericDegreeHom readback is its existing definition. -/
private theorem actualRRNativeEuler_divisor_finiteSum (D : (actualLines% actualRRDivisor) C) :
    actualRRNativeEuler C ((actualLines% actualRRDivisorSheaf) C hregular hdim D) =
      actualRRNativeEuler C (SheafOfModules.unit C.X.ringCatSheaf) +
        ∑ p ∈ D.1.support, (D.1 p : ℝ) * actualRRPrimeGenericDegree C hregular hdim p := by
  change actualRRNativeEuler C
    ((actualLines% actualRRFiniteSheafList) C hregular hdim D.1 D.1.support.toList) =
      actualRRNativeEuler C (SheafOfModules.unit C.X.ringCatSheaf) +
        ∑ p ∈ D.1.support, (D.1 p : ℝ) * actualRRPrimeGenericDegree C hregular hdim p
  simpa only [Finset.sum_map_toList] using
    actualRRNativeEuler_finiteList C hregular hdim D.1 D.1.support.toList

#print axioms actualRRHorizontalUnitDetData_rank_eq_original
#print axioms actualRRHorizontalInsertionEulerRank
#print axioms actualRRNativeEuler_positive
#print axioms actualRRNativeEuler_negative
#print axioms actualRRNativeEuler_divisor_finiteSum
end ArithCoh.Faltings.RiemannRochConstruction
