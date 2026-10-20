import ActualOriginalThetaDivisionChartCoprime
import EllipticCurves.FunctionField.CoordinateRingNormalGeneral

/-! **The marked multiplication-cover normalization chart.**

For the ORIGINAL elliptic curve `E/k` (characteristic `0`, arbitrary Weierstrass coefficients)
and `N = effLevel n`,

  `Localization.Away s ≃ₐ[k] coordRing k (xG E) (QFieldX E n)`,
  `s = ΨSq_N ∈ k[X] ⊆ E.toAffine.CoordinateRing`,

where the right side is the actual normalization (integral closure of the original `x`-line
ring `k[xG]`) in the marked division field `QFieldX E n`, and the universal `X`, `Y` go to the
LITERAL coordinates `x(Qpt E n)`, `y(Qpt E n)`.  Geometrically this is `E ∖ E[N]` over the
original `x`-line through `x ∘ [N]`.

Inputs, all proved: the literal coordinate map and marked field identification
(`ActualOriginalThetaDivisionChartField(Equiv)`), the multiplication-map coordinate
`xG = Φ_N(x(Q))/ΨSq_N(x(Q))` (`…XFormula`), integrality of `x(Q)`, `y(Q)` (`…Integral`),
integrality of `ΨSq_N(x(Q))⁻¹` (`…Coprime`), and normality of the coordinate ring of an elliptic
curve (`elliptic-curves`, `EllipticCurves.FunctionField.CoordinateRingNormalGeneral`), localized
at `s`. -/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartIso
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open AffOrbicurve IntermediateField.algebraAdjoinAdjoin
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartFieldEquiv
open ActualOriginalThetaDivisionChartXFormula ActualOriginalThetaDivisionChartIntegral
open ActualOriginalThetaDivisionChartCoprime
attribute [local instance low] Classical.propDecidable
variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

/-- The division-polynomial-square element `s = ΨSq_N` of the original coordinate ring. -/
def sElem : E.toAffine.CoordinateRing :=
  algebraMap k[X] E.toAffine.CoordinateRing (E.ΨSq (effLevel n : ℤ))

/-- The localization `k[E_aff][1/ΨSq_N]`, the coordinate ring of `E ∖ E[N]`. -/
abbrev Loc := Localization.Away (sElem E n)

/-- The value of the denominator at the literal division point, in `QFieldX E n`. -/
def denom : QFieldX E n := aeval (divisionX E n) (E.ΨSq (effLevel n : ℤ))

theorem coordinateMap_sElem : coordinateMap E n (sElem E n) = denom E n :=
  coordinateMap_poly E n _

omit [CharZero k] in
theorem val_aeval_divisionX (p : k[X]) :
    ((aeval (divisionX E n) p : QFieldX E n) : Ω E) = aeval (ptX (Qpt E n)) p := by
  exact (aeval_algHom_apply ((QFieldX E n).val.restrictScalars k) (divisionX E n) p).symm

omit [CharZero k] in
theorem val_denom : ((denom E n : QFieldX E n) : Ω E) =
    aeval (ptX (Qpt E n)) (E.ΨSq (effLevel n : ℤ)) :=
  val_aeval_divisionX E n _

theorem denom_ne_zero : denom E n ≠ 0 := fun h => ΨSq_eval_divisionX_ne_zero E n (by
  rw [← val_denom, h]; rfl)

theorem denom_inv_mem : (denom E n)⁻¹ ∈ normRing E n := by
  change IsIntegral (A₀ k (xG E)) (denom E n)⁻¹
  refine (isIntegral_algHom_iff (valA E n) Subtype.val_injective).mp ?_
  have : valA E n (denom E n)⁻¹ = (aeval (ptX (Qpt E n)) (E.ΨSq (effLevel n : ℤ)))⁻¹ := by
    rw [map_inv₀]
    exact congrArg _ (val_denom E n)
  rw [this]
  exact inv_ΨSq_integral E n

theorem isUnit_chartPreMap_sElem : IsUnit (chartPreMap E n (sElem E n)) := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨(denom E n)⁻¹, denom_inv_mem E n⟩, Subtype.ext ?_⟩
  change coordinateMap E n (sElem E n) * (denom E n)⁻¹ = 1
  rw [coordinateMap_sElem, mul_inv_cancel₀ (denom_ne_zero E n)]

/-- **The chart map** `k[E_aff][1/ΨSq_N] → coordRing k xG (QFieldX E n)`. -/
def chartMap : Loc E n →ₐ[k] normRing E n :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (sElem E n)) (f := chartPreMap E n)
    (by
      rintro ⟨y, m, rfl⟩
      show IsUnit (chartPreMap E n (sElem E n ^ m))
      rw [map_pow]
      exact (isUnit_chartPreMap_sElem E n).pow m)

theorem chartMap_algebraMap (f : E.toAffine.CoordinateRing) :
    chartMap E n (algebraMap _ (Loc E n) f) = chartPreMap E n f :=
  by rw [chartMap, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl

theorem chartMap_injective : Function.Injective (chartMap E n) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨r, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (sElem E n)) z
  have h1 := congrArg (chartMap E n) (IsLocalization.mk'_spec (Loc E n) r y)
  rw [map_mul, hz, zero_mul, chartMap_algebraMap] at h1
  have hr : r = 0 := chartPreMap_injective E n (by rw [map_zero]; exact h1.symm)
  subst hr
  exact IsLocalization.mk'_zero _

theorem sElem_ne_zero : sElem E n ≠ 0 := fun h => denom_ne_zero E n (by
  rw [← coordinateMap_sElem, h, map_zero])

/-- The marked field identification as an `R`-algebra equivalence, `R` the original coordinate
ring acting on `QFieldX E n` through the literal coordinate map. -/
def markedFieldEquivR :
    letI : Algebra E.toAffine.CoordinateRing (QFieldX E n) :=
      (coordinateMap E n).toRingHom.toAlgebra
    E.toAffine.FunctionField ≃ₐ[E.toAffine.CoordinateRing] QFieldX E n :=
  letI : Algebra E.toAffine.CoordinateRing (QFieldX E n) :=
    (coordinateMap E n).toRingHom.toAlgebra
  AlgEquiv.ofRingEquiv (f := (markedFieldEquiv E n).toRingEquiv) (fun r => by
    change functionFieldMap E n _ = coordinateMap E n r
    rw [functionFieldMap, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl)

/-- The original `x`-line ring maps into the localization: `xG ↦ Φ_N / ΨSq_N`. -/
def lineMap : A₀ k (xG E) →+* Loc E n :=
  ((aeval (algebraMap E.toAffine.CoordinateRing (Loc E n)
      (algebraMap k[X] E.toAffine.CoordinateRing (E.Φ (effLevel n : ℤ))) *
      IsLocalization.Away.invSelf (sElem E n))).comp
    (Polynomial.algEquivOfTranscendental k (xG E) (transcendental_xG E)).symm.toAlgHom).toRingHom

/-- The composite `k[E_aff][1/ΨSq_N] → normRing → QFieldX E n → Ω`. -/
def omegaMap : Loc E n →ₐ[k] Ω E :=
  ((QFieldX E n).val.restrictScalars k).comp ((normRing E n).val.comp (chartMap E n))

theorem omegaMap_algebraMap (f : E.toAffine.CoordinateRing) :
    omegaMap E n (algebraMap _ (Loc E n) f) = ((coordinateMap E n f : QFieldX E n) : Ω E) := by
  change ((chartMap E n (algebraMap _ (Loc E n) f) : QFieldX E n) : Ω E) = _
  rw [chartMap_algebraMap]
  rfl

theorem omegaMap_invSelf :
    omegaMap E n (IsLocalization.Away.invSelf (sElem E n)) =
      (aeval (ptX (Qpt E n)) (E.ΨSq (effLevel n : ℤ)))⁻¹ := by
  have h := congrArg (omegaMap E n) (IsLocalization.Away.mul_invSelf (S := Loc E n) (sElem E n))
  rw [map_mul, map_one, omegaMap_algebraMap, coordinateMap_sElem, val_denom] at h
  exact (eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h))

theorem omegaMap_gen :
    omegaMap E n (algebraMap E.toAffine.CoordinateRing (Loc E n)
      (algebraMap k[X] E.toAffine.CoordinateRing (E.Φ (effLevel n : ℤ))) *
      IsLocalization.Away.invSelf (sElem E n)) = xG E := by
  rw [map_mul, omegaMap_algebraMap, omegaMap_invSelf, coordinateMap_poly, val_aeval_divisionX,
    xG_eq_Φ_div_ΨSq E n, div_eq_mul_inv]

theorem chartMap_lineMap (a : A₀ k (xG E)) :
    ((chartMap E n (lineMap E n a) : normRing E n) : QFieldX E n) =
      algebraMap (A₀ k (xG E)) (QFieldX E n) a := by
  obtain ⟨p, rfl⟩ := (Polynomial.algEquivOfTranscendental k (xG E) (transcendental_xG E)).surjective a
  apply Subtype.val_injective
  change omegaMap E n (lineMap E n _) = _
  have hl : lineMap E n (Polynomial.algEquivOfTranscendental k (xG E) (transcendental_xG E) p) =
      aeval (algebraMap E.toAffine.CoordinateRing (Loc E n)
        (algebraMap k[X] E.toAffine.CoordinateRing (E.Φ (effLevel n : ℤ))) *
        IsLocalization.Away.invSelf (sElem E n)) p := by
    simp only [lineMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp,
      Function.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  rw [hl, ← aeval_algHom_apply, omegaMap_gen, algEquivOfTranscendental_apply]
  change _ = ((aeval (⟨xG E, Algebra.self_mem_adjoin_singleton k (xG E)⟩ : A₀ k (xG E)) p :
    A₀ k (xG E)) : Ω E)
  exact aeval_algHom_apply (A₀ k (xG E)).val
    ⟨xG E, Algebra.self_mem_adjoin_singleton k (xG E)⟩ p

theorem chartMap_surjective : Function.Surjective (chartMap E n) := by
  intro z
  let φ : Loc E n →ₐ[k] QFieldX E n := (normRing E n).val.comp (chartMap E n)
  letI : Algebra (Loc E n) (QFieldX E n) := φ.toRingHom.toAlgebra
  letI : Algebra E.toAffine.CoordinateRing (QFieldX E n) :=
    (coordinateMap E n).toRingHom.toAlgebra
  haveI : IsScalarTower E.toAffine.CoordinateRing (Loc E n) (QFieldX E n) :=
    IsScalarTower.of_algebraMap_eq fun r =>
      (congrArg Subtype.val (chartMap_algebraMap E n r)).symm
  haveI : IsFractionRing E.toAffine.CoordinateRing (QFieldX E n) :=
    IsLocalization.isLocalization_of_algEquiv _ (markedFieldEquivR E n)
  haveI : IsFractionRing (Loc E n) (QFieldX E n) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers (sElem E n)) (Loc E n) (QFieldX E n)
  haveI : IsIntegrallyClosed (Loc E n) :=
    isIntegrallyClosed_of_isLocalization (Loc E n) (Submonoid.powers (sElem E n))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (sElem_ne_zero E n))
  have hz : IsIntegral (A₀ k (xG E)) (z : QFieldX E n) := z.2
  obtain ⟨P, hPm, hP⟩ := hz
  have hint : IsIntegral (Loc E n) (z : QFieldX E n) := by
    refine ⟨P.map (lineMap E n), hPm.map _, ?_⟩
    rw [eval₂_map]
    have hcomp : (algebraMap (Loc E n) (QFieldX E n)).comp (lineMap E n) =
        algebraMap (A₀ k (xG E)) (QFieldX E n) :=
      RingHom.ext fun a => chartMap_lineMap E n a
    rw [hcomp]
    exact hP
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨y, Subtype.ext hy⟩

/-- **The marked multiplication-cover normalization chart.** -/
def chartEquiv : Loc E n ≃ₐ[k] normRing E n :=
  AlgEquiv.ofBijective (chartMap E n) ⟨chartMap_injective E n, chartMap_surjective E n⟩

theorem chartEquiv_x :
    (chartEquiv E n (algebraMap _ (Loc E n) (CoordinateRing.mk E.toAffine (C X))) :
      QFieldX E n) = divisionX E n := by
  change (chartMap E n _ : QFieldX E n) = _
  rw [chartMap_algebraMap, chartPreMap_x]

theorem chartEquiv_y :
    (chartEquiv E n (algebraMap _ (Loc E n) (CoordinateRing.mk E.toAffine X)) :
      QFieldX E n) = divisionY E n := by
  change (chartMap E n _ : QFieldX E n) = _
  rw [chartMap_algebraMap, chartPreMap_y]

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartIso
