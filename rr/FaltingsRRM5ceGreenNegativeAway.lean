import FaltingsRRHorizontalSectionGreen
import FaltingsRRPublicNamesUnfold

/-! # M5ce-close, Green dictionary, step 1: the negative horizontal prime datum off its support

For a horizontal prime `p` and a complex point `q` that is not one of the points of `p_σ`, the
point-fibre Green datum of `I_p = O(−p)` at `q` (the private `actualRRHorizontalNegativePointGreenDatum`,
public name `RR.horizontalNegativePointGreenDatum`) is
* coordinate: the literal fibre functional of the ideal inclusion `I_p → O`
  (`actualRRPrimeIdealPointFunctional`), independent of the selected chart;
* coefficient: `∏_j G(x_j, q)` over the ordered points `x_j` of `p_σ`.
Hence `‖v‖_G = |ι(v)| / ∏_j G(x_j, q)` (`m5ce_horizontalNegative_norm_away`). Through the whole
signed recursion, the coefficient of `O(D)` off the support is
`∏_{p ∈ ps} (∏_j G(x^p_j, q))^{−d_p}` (`m5ce_listCoef_away`; layers `m5ce_negativeCoef_away`,
`m5ce_powerCoef_away`, `m5ce_integerCoef_away`).

Private names of other modules used (through macros): `actualRRPrimeAwayCoordinate_inclusion`
(`FaltingsRRHorizontalSectionGreen`), the datum and chart definitions of
`FaltingsRRActualFiniteSignedPointGreenNorm`, `FaltingsRRActualHorizontalSelectedAwayCoordinate`,
`FaltingsRRActualHorizontalArithmeticAwayGreen`.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct

local macro "nsg%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRHorizontalSectionGreen
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nfm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nsa%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedAwayCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "naw%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticAwayGreen
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceNATopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)

/-- **The negative horizontal prime datum off its support.** -/
theorem m5ce_horizontalNegativeDatum_away (q : ComplexRationalPoint C σ)
    (hq : ∀ j, RR.horizontalOrderedPoint C hregular hdim σ p hp j ≠ q) :
    (RR.horizontalNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p hp q).coordinate.toLinearMap =
      actualRRPrimeIdealPointFunctional C p σ q ∧
    (RR.horizontalNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p hp q).coefficient =
      ∏ k, complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
        (RR.horizontalOrderedPoint C hregular hdim σ p hp k) q := by
  have h : ¬ ∃ j, RR.horizontalOrderedPoint C hregular hdim σ p hp j = q := fun ⟨j, hj⟩ => hq j hj
  constructor
  · dsimp only [RR.PointGreenDatum.coordinate, RR.horizontalNegativePointGreenDatum]
    rw [RR.horizontalNegativePointGreenDatum_eq_1, dif_neg h]
    dsimp only []
    rw [(nsa% actualRRHorizontalOriginalPrimeAwayCoordinates.eq_1)]
    refine LinearMap.ext fun v => ?_
    exact (nsg% actualRRPrimeAwayCoordinate_inclusion) (C := C) (hregular := hregular)
      (hdim := hdim) (q := p) (σ := σ) (x := q) (hq := hp) _ _ _ _ _ _ v
  · dsimp only [RR.PointGreenDatum.coefficient, RR.horizontalNegativePointGreenDatum]
    rw [RR.horizontalNegativePointGreenDatum_eq_1, dif_neg h]
    dsimp only []
    rw [(naw% actualRRHorizontalAffine_allOriginalGreenProduct.eq_1)]

/-- **The Green norm of `O(−p)` off `p_σ`**: `‖v‖ = |ι(v)| / ∏_j G(x_j, q)`. -/
theorem m5ce_horizontalNegative_norm_away (q : ComplexRationalPoint C σ)
    (hq : ∀ j, RR.horizontalOrderedPoint C hregular hdim σ p hp j ≠ q)
    (v : GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      (RR.primeNegative C p)) q.val) :
    coreNorm (actualRRHorizontalPrimeNegativeGreenCore C hregular hdim σ hSmooth P A hConnected p hp q) v =
      ‖actualRRPrimeIdealPointFunctional C p σ q v‖ /
        ∏ k, complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
          (RR.horizontalOrderedPoint C hregular hdim σ p hp k) q := by
  obtain ⟨h1, h2⟩ := m5ce_horizontalNegativeDatum_away C hregular hdim σ hSmooth P A hConnected p hp q hq
  unfold actualRRHorizontalPrimeNegativeGreenCore
  rw [(nfm% actualRRPointGreenDatumCore.eq_1)]
  refine (geometricFibreWeightedHermitianCore_norm _ _ _ _
    ((nfm% ActualRRPointGreenDatum.coefficient_pos) _) v).trans ?_
  rw [← h2, ← h1]
  rfl

/-! ### The coefficient off the support, through the whole signed recursion -/

/-- `∏_j G(x_j, q)` for a horizontal prime, `1` for a vertical one. -/
def m5ceNegCoef (p : RR.Prime C) (q : ComplexRationalPoint C σ) : ℝ :=
  if hp : (C.f p.1).asIdeal = ⊥ then
    ∏ k, complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
      (RR.horizontalOrderedPoint C hregular hdim σ p hp k) q
  else 1

/-- `q` is not a point of `p_σ`. -/
def m5ceAway (p : RR.Prime C) (q : ComplexRationalPoint C σ) : Prop :=
  ∀ hp : (C.f p.1).asIdeal = ⊥, ∀ j, RR.horizontalOrderedPoint C hregular hdim σ p hp j ≠ q

theorem m5ce_negativeCoef_away (p : RR.Prime C) (q : ComplexRationalPoint C σ)
    (hq : m5ceAway C hregular hdim σ p q) :
    RR.PointGreenDatum.coefficient C σ
      (RR.primeNegativePointGreenDatum C hregular hdim σ hSmooth P A hConnected p q) =
      m5ceNegCoef C hregular hdim σ hSmooth P A hConnected p q := by
  dsimp only [RR.PointGreenDatum.coefficient, RR.primeNegativePointGreenDatum]
  rw [RR.primeNegativePointGreenDatum_eq_1]
  unfold m5ceNegCoef
  split_ifs with hp
  · exact (m5ce_horizontalNegativeDatum_away C hregular hdim σ hSmooth P A hConnected p hp q
      (hq hp)).2
  · rfl

theorem m5ce_powerCoef_away (p : RR.Prime C) (q : ComplexRationalPoint C σ)
    (hq : m5ceAway C hregular hdim σ p q) (b : Bool) (n : ℕ) :
    RR.PointGreenDatum.coefficient C σ
      (RR.primePowerPointGreenDatum C hregular hdim σ hSmooth P A hConnected p b n q) =
      (if b then (m5ceNegCoef C hregular hdim σ hSmooth P A hConnected p q)⁻¹
        else m5ceNegCoef C hregular hdim σ hSmooth P A hConnected p q) ^ n := by
  have hneg := m5ce_negativeCoef_away C hregular hdim σ hSmooth P A hConnected p q hq
  dsimp only [RR.PointGreenDatum.coefficient, RR.primeNegativePointGreenDatum] at hneg
  induction n with
  | zero =>
    dsimp only [RR.PointGreenDatum.coefficient, RR.primePowerPointGreenDatum]
    rw [RR.primePowerPointGreenDatum_eq_1, pow_zero]
    rfl
  | succ n ih =>
    dsimp only [RR.PointGreenDatum.coefficient, RR.primePowerPointGreenDatum] at ih ⊢
    rw [RR.primePowerPointGreenDatum_eq_2]
    rw [(nfm% actualRRTensorPointGreenDatum.eq_1)]
    cases b
    · dsimp only
      rw [hneg, ih]
      simp only [Bool.false_eq_true, ↓reduceIte, pow_succ]
      ring
    · dsimp only
      rw [(nfm% actualRRPrimePositivePointGreenDatum.eq_1)]
      dsimp only
      rw [hneg, ih]
      simp only [↓reduceIte, pow_succ]
      ring

theorem m5ce_integerCoef_away (p : RR.Prime C) (q : ComplexRationalPoint C σ)
    (hq : m5ceAway C hregular hdim σ p q) (z : ℤ) :
    RR.PointGreenDatum.coefficient C σ
      (RR.integerPrimePointGreenDatum C hregular hdim σ hSmooth P A hConnected p z q) =
      (m5ceNegCoef C hregular hdim σ hSmooth P A hConnected p q) ^ (-z) := by
  have hT := m5ce_powerCoef_away C hregular hdim σ hSmooth P A hConnected p q hq true
  have hF := m5ce_powerCoef_away C hregular hdim σ hSmooth P A hConnected p q hq false
  dsimp only [RR.PointGreenDatum.coefficient, RR.primePowerPointGreenDatum] at hT hF
  dsimp only [RR.PointGreenDatum.coefficient, RR.integerPrimePointGreenDatum]
  cases z with
  | ofNat n =>
    rw [RR.integerPrimePointGreenDatum_eq_1, hT n]
    simp only [↓reduceIte, Int.ofNat_eq_natCast, zpow_neg, zpow_natCast, inv_pow]
  | negSucc n =>
    rw [RR.integerPrimePointGreenDatum_eq_2, hF (n + 1)]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_negSucc]
    norm_cast

/-- **The Green coefficient of `O(D)` off the support**:
`coef_q = ∏_{p ∈ ps} (∏_j G(x^p_j, q))^{−d_p}`. -/
theorem m5ce_listCoef_away (d : RR.Prime C →₀ ℤ) (ps : List (RR.Prime C))
    (q : ComplexRationalPoint C σ) (hq : ∀ p ∈ ps, m5ceAway C hregular hdim σ p q) :
    RR.PointGreenDatum.coefficient C σ
      (RR.finiteSheafListPointGreenDatum C hregular hdim σ hSmooth P A hConnected d ps q) =
      (ps.map fun p => (m5ceNegCoef C hregular hdim σ hSmooth P A hConnected p q) ^ (-d p)).prod := by
  induction ps with
  | nil =>
    dsimp only [RR.PointGreenDatum.coefficient, RR.finiteSheafListPointGreenDatum]
    rw [RR.finiteSheafListPointGreenDatum_eq_1]
    rfl
  | cons p ps ih =>
    have hI := m5ce_integerCoef_away C hregular hdim σ hSmooth P A hConnected p q
      (hq p List.mem_cons_self) (d p)
    have ih' := ih (fun p' hp' => hq p' (List.mem_cons_of_mem _ hp'))
    dsimp only [RR.PointGreenDatum.coefficient, RR.finiteSheafListPointGreenDatum,
      RR.integerPrimePointGreenDatum] at hI ih' ⊢
    rw [RR.finiteSheafListPointGreenDatum_eq_2, (nfm% actualRRTensorPointGreenDatum.eq_1)]
    dsimp only
    rw [hI, ih', List.map_cons, List.prod_cons]

end ArithCoh.Faltings.RiemannRochConstruction
