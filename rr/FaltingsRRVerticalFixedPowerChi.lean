import FaltingsRRVerticalSignedStep

/-! SOURCE ONLY / UNCOMPILED. Telescoping is along the literal signed power
and literal suffix used by finite06. No support ordering/descent theorem and
no universal divisor recurrence is imposed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
local macro "powerChiLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiNativeDivisor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeDivisorDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
section Power
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (powerChiLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
  (hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x)
  (hνpos : ∀ w x, x ≠ 0 → 0 < ν w x)
local notation "Power" b:arg n:arg => (powerChiLines% actualRRPrimePower) C hregular hdim p b n
local notation "hPower" b:arg n:arg => (powerChiLines% actualRRPrimePower_locallyRankOne) C hregular hdim p b n
local notation "M" b:arg n:arg => sheafTensor (Power b n) N
local notation "hM" b:arg n:arg => sheafTensor_locallyRankOne (Power b n) N (hPower b n) hN
local notation "v" => (powerChiLines% actualRRVerticalPlace) C p hp
local notation "hx" => (powerChiLines% actualRRVerticalPlace_image) C p hp
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension C p v hx
  (SheafOfModules.unit (originalVerticalComponentScheme C p v hx).ringCatSheaf)
  (originalUnit_locallyRankOne _)
local notation "logNv" => Real.log (Ideal.absNorm (v).asIdeal : ℝ)
local notation "α" => actualRRNativePrimeRestrictionDegree C p hp hregular hdim p
local notation "dN" => actualRRNativeRestrictionDegree C p hp N hN

/-- Exactly the whole-power unit norm, shown below to telescope by the same
arithmetic associators that occur in the fixed signed construction. -/
def actualRRVerticalPowerTailNorm (positive : Bool) (n : ℕ) (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding (M positive n)) → ℝ :=
  fun x => ν w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
    (actualRRVerticalPowerTailComplexIso C hregular hdim p hp w.embedding N hN positive n) x)

include hν in
theorem actualRRVerticalPowerTailNorm_hom (positive : Bool) (n : ℕ)
    (w : InfinitePlace K) (c : ℂ) x :
    actualRRVerticalPowerTailNorm C hregular hdim p hp N hN ν positive n w (c • x) =
      ‖c‖ * actualRRVerticalPowerTailNorm C hregular hdim p hp N hN ν positive n w x := by
  dsimp only [actualRRVerticalPowerTailNorm]
  rw [map_smul, hν]

include hνpos in
theorem actualRRVerticalPowerTailNorm_pos (positive : Bool) (n : ℕ)
    (w : InfinitePlace K) x (hx : x ≠ 0) :
    0 < actualRRVerticalPowerTailNorm C hregular hdim p hp N hN ν positive n w x :=
  hνpos w _ ((LinearEquiv.map_ne_zero_iff _).mpr hx)

local notation "μ" b:arg n:arg => actualRRVerticalPowerTailNorm C hregular hdim p hp N hN ν b n
local notation "χN" => (powerChiDensity% originalPointNormHaarChi) C N hN ν
local notation "χM" b:arg n:arg => (powerChiDensity% originalPointNormHaarChi) C
  (M b n) (hM b n) (μ b n)

/-- Full signed natural-power head, including zero and both signs. -/
theorem actualRRVerticalPowerHaarChi_increment (positive : Bool) (n : ℕ) :
    (χM positive n) - χN =
      (let z : ℝ := if positive then n else -(n : ℝ)
       z * (dN : ℝ) + z * (z + 1) / 2 * (α : ℝ) + z * (χO : ℝ)) * logNv := by
  induction n with
  | zero =>
      have hn : μ positive 0 = fun w x => ν w
          (determinantEquiv (baseHom (complexFibreMap C w.embedding))
            ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso
              (sheafTensorLeftUnitIso N)) x) := by
        funext w x
        dsimp only [actualRRVerticalPowerTailNorm]
        rw [actualRRVerticalPowerTailComplexIso_zero]
      rw [hn, originalPointNormHaarChi_arithmeticIso C _ N _ hN
        (sheafTensorLeftUnitIso N) ν hν hνpos]
      cases positive <;> simp
  | succ n ih =>
      let F := if positive then (powerChiLines% actualRRPrimePositive) C hregular hdim p
        else (powerChiLines% actualRRPrimeNegative) C p
      have hF : LocallyRankOne F := by
        cases positive
        · exact (powerChiLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
        · exact (powerChiLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
      let A := tensorAssocLineIso F (Power positive n) N hF (hPower positive n) hN
      let Q := sheafTensor F (M positive n)
      let hQ := sheafTensor_locallyRankOne F (M positive n) hF (hM positive n)
      let η := actualRRVerticalSignedStepNorm C hregular hdim p hp
        (M positive n) (hM positive n) (μ positive n) positive
      have hμ := actualRRVerticalPowerTailNorm_hom C hregular hdim p hp N hN ν hν positive n
      have hμpos := actualRRVerticalPowerTailNorm_pos C hregular hdim p hp N hN ν hνpos positive n
      have hη := actualRRVerticalSignedStepNorm_hom C hregular hdim p hp
        (M positive n) (hM positive n) (μ positive n) hμ positive
      have hηpos := actualRRVerticalSignedStepNorm_pos C hregular hdim p hp
        (M positive n) (hM positive n) (μ positive n) hμpos positive
      have he := originalPointNormHaarChi_arithmeticIso C (M positive (n+1)) Q
        (hM positive (n+1)) hQ A η hη hηpos
      have hn : (fun w x => η w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
          ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso A) x)) =
          μ positive (n+1) := by
        funext w x
        dsimp only [actualRRVerticalPowerTailNorm]
        rw [actualRRVerticalPowerTailComplexIso_succ, fixedHeadDeterminantEquiv_trans,
          fixedHeadDeterminantEquiv_trans]
        rfl
      rw [hn] at he
      have hs := actualRRVerticalSignedPacket_increment C hregular hdim p hp
        (M positive n) (hM positive n) (μ positive n) hμ hμpos positive
      have hd : actualRRNativeRestrictionDegree C p hp (M positive n) (hM positive n) =
          (n : ℤ) * (if positive then α else -α) + dN := by
        rw [actualRRNativeRestrictionDegree_tensor, actualRRNativePrimePowerRestrictionDegree]
      calc
        (χM positive (n+1)) - χN =
          ((powerChiDensity% originalPointNormHaarChi) C Q hQ η - (χM positive n)) +
            ((χM positive n) - χN) := by rw [he]; ring
        _ = _ := by
          rw [hs, ih, hd]
          cases positive <;> simp only [Bool.false_eq_true, ↓reduceIte,
            Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg,
            Nat.cast_add, Nat.cast_one] <;> ring

/-- Literal integer-factor unit transport, before fixing the ambient list. -/
def actualRRVerticalIntegerTailNorm (z : ℤ) (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding
      (sheafTensor ((powerChiLines% actualRRIntegerPrimeSheaf) C hregular hdim p z) N)) → ℝ :=
  fun x => ν w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
    (verticalTensorUnitTail (complexFibreι C w.embedding) _ N
      ((powerChiLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim p z) hN
      ((powerChiFactors% actualRRVerticalIntegerPrimeComplexUnitIso)
        C hregular hdim p hp w.embedding z)) x)

/-- All integer exponents, retaining both signs and the zero-power unit. -/
theorem actualRRVerticalIntegerHaarChi_increment (z : ℤ) :
    (powerChiDensity% originalPointNormHaarChi) C
      (sheafTensor ((powerChiLines% actualRRIntegerPrimeSheaf) C hregular hdim p z) N)
      (sheafTensor_locallyRankOne _ N
        ((powerChiLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim p z) hN)
      (actualRRVerticalIntegerTailNorm C hregular hdim p hp N hN ν z) - χN =
      ((z : ℝ) * (dN : ℝ) + (z : ℝ) * ((z : ℝ) + 1) / 2 * (α : ℝ) +
        (z : ℝ) * (χO : ℝ)) * logNv := by
  cases z with
  | ofNat n =>
      exact actualRRVerticalPowerHaarChi_increment C hregular hdim p hp N hN ν hν hνpos true n
  | negSucc n =>
      have h := actualRRVerticalPowerHaarChi_increment C hregular hdim p hp N hN ν hν hνpos false (n+1)
      simpa only [Bool.false_eq_true, ↓reduceIte, Int.negSucc_eq,
        Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one] using h
end Power

section FixedList
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "Prime" => (powerChiLines% actualRRPrime) C
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding
    (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0 : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (d : ((powerChiLines% actualRRPrime) C) →₀ ℤ) (ps : List ((powerChiLines% actualRRPrime) C)) (p : ((powerChiLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal ≠ ⊥)

/-- Same finite06 packet, exposed only as an abbreviation for the fixed chain. -/
abbrev actualRRFixedListNormPacket (qs : List Prime) (w : InfinitePlace K) :=
  (powerChiNorm% actualRRFiniteSignedNormList) C w.embedding hSmooth (P w) (A w)
    (hConnected w) hregular hdim (ν0 w) (hν0 w) (hν0pos w) d qs

/-- Arithmetic chi of the exact list carrier with its actual constructed norm. -/
def actualRRFixedListHaarChi (qs : List Prime) : ℝ :=
  (powerChiDensity% originalPointNormHaarChi) C
    ((powerChiLines% actualRRFiniteSheafList) C hregular hdim d qs)
    ((powerChiLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d qs)
    (fun w => (actualRRFixedListNormPacket C hregular hdim hSmooth P A hConnected ν0 hν0 hν0pos d qs w).val)

local notation "Tail" => (powerChiLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "hTail" => (powerChiLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
local notation "η" w:arg => actualRRFixedListNormPacket C hregular hdim hSmooth P A hConnected ν0 hν0 hν0pos d ps w
local notation "νTail" => fun w : InfinitePlace K => (η w).val
local notation "χList" qs:arg => actualRRFixedListHaarChi C hregular hdim hSmooth P A hConnected ν0 hν0 hν0pos d qs
local notation "v" => (powerChiLines% actualRRVerticalPlace) C p hp
local notation "hx" => (powerChiLines% actualRRVerticalPlace_image) C p hp
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension C p v hx
  (SheafOfModules.unit (originalVerticalComponentScheme C p v hx).ringCatSheaf)
  (originalUnit_locallyRankOne _)

/-- COMPLETE vertical whole-integer HEAD chi readback on the SAME finite06
norm. It is not yet the intersection-kernel restriction evaluation. -/
theorem actualRRFixedVerticalWholeHeadHaarChi_increment :
    (χList (p::ps)) - (χList ps) =
      ((d p : ℝ) * (actualRRNativeRestrictionDegree C p hp Tail hTail : ℝ) +
        (d p : ℝ) * ((d p : ℝ) + 1) / 2 *
          (actualRRNativePrimeRestrictionDegree C p hp hregular hdim p : ℝ) +
        (d p : ℝ) * (χO : ℝ)) * Real.log (Ideal.absNorm (v).asIdeal : ℝ) := by
  have hn : (fun w => (actualRRFixedListNormPacket C hregular hdim hSmooth P A hConnected
      ν0 hν0 hν0pos d (p::ps) w).val) =
      actualRRVerticalIntegerTailNorm C hregular hdim p hp Tail hTail νTail (d p) := by
    funext w x
    rw [actualRRFixedVerticalHeadNorm_readback C hregular hdim hSmooth P A hConnected
      ν0 hν0 hν0pos d ps p hp w x,
      actualRRVerticalConsPullbackIso_eq_power C hregular hdim p hp w.embedding d ps]
    rfl
  unfold actualRRFixedListHaarChi
  rw [hn]
  exact actualRRVerticalIntegerHaarChi_increment C hregular hdim p hp Tail hTail νTail
    (fun w => (η w).property.1) (fun w => (η w).property.2) (d p)
end FixedList

section CanonicalFixedList
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Prime" => (powerChiLines% actualRRPrime) (C₀)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap ((C.toProjectiveFlatRelativeCurve))))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint (C₀) w.embedding) :=
  complexRationalPointTopology (C₀) w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition ((C.toProjectiveFlatRelativeCurve)) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity ((C.toProjectiveFlatRelativeCurve)) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint ((C.toProjectiveFlatRelativeCurve)) w.embedding))
  (ν0 : ∀ w : InfinitePlace K, pointLambda ((C.toProjectiveFlatRelativeCurve)) w.embedding (complexLine ((C.toProjectiveFlatRelativeCurve)) w.embedding
    (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0 : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : (powerChiLines% actualRRDivisor) ((C.toProjectiveFlatRelativeCurve)))
  (eOmega : (powerChiLines% actualRRDivisorSheaf) ((C.toProjectiveFlatRelativeCurve)) hregular hdim omega_rel ≅ omegaAdj C)
  (d : ((powerChiLines% actualRRPrime) ((C.toProjectiveFlatRelativeCurve))) →₀ ℤ) (ps : List ((powerChiLines% actualRRPrime) ((C.toProjectiveFlatRelativeCurve)))) (p : ((powerChiLines% actualRRPrime) ((C.toProjectiveFlatRelativeCurve)))) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "χList" qs:arg => actualRRFixedListHaarChi (C₀) hregular hdim hSmooth P A hConnected ν0 hν0 hν0pos d qs
local notation "v" => (powerChiLines% actualRRVerticalPlace) (C₀) p hp
local notation "Tail" => (powerChiLines% actualRRFiniteSheafList) (C₀) hregular hdim d ps
local notation "hTail" => (powerChiLines% actualRRFiniteSheafList_locallyRankOne) (C₀) hregular hdim d ps

include eOmega in
/-- The actual two-row canonical correction has now been substituted.
Only restriction-to-the-actual-intersection-kernel remains to rewrite the
three independent geometric degrees into the actual quadratic intersection. -/
theorem actualRRFixedVerticalWholeHeadHaarChi_canonical :
    (χList (p::ps)) - (χList ps) =
      ((d p : ℝ) * (actualRRNativeRestrictionDegree (C₀) p hp Tail hTail : ℝ) +
        (d p : ℝ)^2 / 2 *
          (actualRRNativePrimeRestrictionDegree (C₀) p hp hregular hdim p : ℝ) -
        (d p : ℝ) / 2 * ((powerChiNativeDivisor% actualRRNativeDivisorRestrictionDegree)
          (C₀) hregular hdim omega_rel p hp : ℝ)) *
        Real.log (Ideal.absNorm (v).asIdeal : ℝ) := by
  rw [actualRRFixedVerticalWholeHeadHaarChi_increment]
  have hc := actualRRCanonicalNativeRestrictionDegree_add_prime
    C hregular hdim p hp omega_rel eOmega
  have hcR : ((powerChiNativeDivisor% actualRRNativeDivisorRestrictionDegree)
      (C₀) hregular hdim omega_rel p hp : ℝ) +
      (actualRRNativePrimeRestrictionDegree (C₀) p hp hregular hdim p : ℝ) =
      -2 * (originalVerticalComponent_anyLine_eulerDimension (C₀) p v
        ((powerChiLines% actualRRVerticalPlace_image) (C₀) p hp)
        (SheafOfModules.unit (originalVerticalComponentScheme (C₀) p v
          ((powerChiLines% actualRRVerticalPlace_image) (C₀) p hp)).ringCatSheaf)
        (originalUnit_locallyRankOne _) : ℝ) := by exact_mod_cast hc
  congr 1
  nlinarith [congrArg (fun t : ℝ => (d p : ℝ) * t) hcR]
end CanonicalFixedList
end ArithCoh.Faltings.RiemannRochConstruction
