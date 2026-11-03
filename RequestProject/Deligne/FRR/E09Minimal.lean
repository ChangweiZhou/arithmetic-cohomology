import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import RequestProject.Deligne.FRR.E09Tate

/-! # E09 step (2): minimality of Weierstrass models with multiplicative reduction (worker wF1)

* `frr_isMinimal_of_c₄`: over a DVR `R` with fraction field `K`, an integral Weierstrass equation
  whose `c₄` is a `v`-unit is minimal (Mathlib's `WeierstrassCurve.IsMinimal`): a change of
  variables with integral result has `v(u⁻¹) ≤ 1` from `c₄' = u⁻⁴c₄`, hence `Δ' = u⁻¹²Δ` does not
  increase the valuation.
* `frrTate_baseChange_isMinimal`, `frrTate_baseChange_valuation_Δ`: for a Tate parameter
  `φ : ℤ⟦q⟧ → R`, the Tate equation over `K` is minimal and `val(Δ_min) = val(φ q)`.
-/

set_option autoImplicit false
noncomputable section
open PowerSeries IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

namespace ArithCoh.Deligne.FRR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- `c₄` of an integral Weierstrass equation is integral. -/
theorem frr_valuation_c₄_le_one (W : WeierstrassCurve K) [hW : W.IsIntegral R] :
    valuation K (maximalIdeal R) W.c₄ ≤ 1 := by
  obtain ⟨Wi, hWi⟩ := hW.integral
  rw [hWi, WeierstrassCurve.map_c₄]
  exact valuation_le_one (maximalIdeal R) _

/-- A unit of `R` has valuation `1`. -/
theorem frr_valuation_unit (r : R) (hr : IsUnit r) :
    valuation K (maximalIdeal R) (algebraMap R K r) = 1 := by
  obtain ⟨s, hs⟩ := hr.exists_right_inv
  have h1 := valuation_le_one (K := K) (maximalIdeal R) r
  have h2 := valuation_le_one (K := K) (maximalIdeal R) s
  have h3 : valuation K (maximalIdeal R) (algebraMap R K r) *
      valuation K (maximalIdeal R) (algebraMap R K s) = 1 := by
    rw [← map_mul, ← map_mul, hs, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := h3.symm
    _ ≤ valuation K (maximalIdeal R) (algebraMap R K r) :=
        mul_le_of_le_one_right zero_le' h2

/-- **A `v`-unit `c₄` makes an integral Weierstrass equation minimal.** -/
theorem frr_isMinimal_of_c₄ (W : WeierstrassCurve K) [hW : W.IsIntegral R]
    (hc₄ : valuation K (maximalIdeal R) W.c₄ = 1) : W.IsMinimal R := by
  refine ⟨⟨by simpa using hW, ?_⟩⟩
  intro C hC _
  haveI : (C • W).IsIntegral R := hC
  have h4 := frr_valuation_c₄_le_one R (C • W)
  rw [WeierstrassCurve.variableChange_c₄, map_mul, hc₄, mul_one, map_pow] at h4
  have hu : valuation K (maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) ≤ 1 :=
    (pow_le_one_iff_of_nonneg zero_le' (by norm_num)).mp h4
  simp only [one_smul]
  rw [← Subtype.coe_le_coe, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral, WeierstrassCurve.variableChange_Δ,
    map_mul, map_pow]
  exact mul_le_of_le_one_left zero_le' (pow_le_one₀ zero_le' hu)

/-- The Tate curve specialised along `φ : ℤ⟦q⟧ → R`, over the fraction field `K`. -/
def frrTateSpecial (φ : PowerSeries ℤ →+* R) : WeierstrassCurve K :=
  (frrTateCurve.map φ).baseChange K

instance frrTateSpecial_isIntegral (φ : PowerSeries ℤ →+* R) :
    (frrTateSpecial R (K := K) φ).IsIntegral R := ⟨⟨_, rfl⟩⟩

/-- **The specialised Tate equation is minimal.** -/
instance frrTate_baseChange_isMinimal (φ : PowerSeries ℤ →+* R) :
    (frrTateSpecial R (K := K) φ).IsMinimal R := by
  refine frr_isMinimal_of_c₄ R _ ?_
  rw [frrTateSpecial, WeierstrassCurve.map_c₄]
  exact frr_valuation_unit R _ (frrTate_map_Δ_associated φ).2

/-- **`val(Δ_min) = val(q₀)`** for the specialised Tate equation (`q₀ = φ q`). -/
theorem frrTate_baseChange_valuation_Δ (φ : PowerSeries ℤ →+* R) :
    valuation K (maximalIdeal R) (frrTateSpecial R (K := K) φ).Δ =
      valuation K (maximalIdeal R) (algebraMap R K (φ X)) := by
  obtain ⟨w, hw⟩ := (frrTate_map_Δ_associated φ).1
  rw [frrTateSpecial, WeierstrassCurve.map_Δ, ← hw, map_mul, map_mul,
    frr_valuation_unit R _ w.isUnit, mul_one]

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The chosen integral model of the specialised Tate equation is `φ_* E` itself. -/
theorem frrTate_integralModel (φ : PowerSeries ℤ →+* R) :
    (frrTateSpecial R (K := K) φ).integralModel R = frrTateCurve.map φ := by
  have h := ((frrTateSpecial_isIntegral R (K := K) φ).integral).choose_spec
  exact WeierstrassCurve.map_injective (IsFractionRing.injective R K) h.symm

/-- **The reduction is the nodal cubic** when `q₀ = φ q` lies in the maximal ideal. -/
theorem frrTate_reduction (φ : PowerSeries ℤ →+* R)
    (hq : φ X ∈ IsLocalRing.maximalIdeal R) :
    (frrTateSpecial R (K := K) φ).reduction R = frrNodalCubic (IsLocalRing.ResidueField R) := by
  obtain ⟨A, hA⟩ := X_dvd_iff.mpr frrTateA4_constantCoeff
  obtain ⟨B, hB⟩ := X_dvd_iff.mpr frrTateA6_constantCoeff
  have h0 : ∀ C : PowerSeries ℤ, IsLocalRing.residue R (φ (X * C)) = 0 := fun C => by
    rw [map_mul, IsLocalRing.residue_eq_zero_iff]
    exact Ideal.mul_mem_right _ _ hq
  rw [WeierstrassCurve.reduction, frrTate_integralModel, WeierstrassCurve.map_map]
  simp only [frrTateCurve, frrNodalCubic, WeierstrassCurve.map, RingHom.comp_apply, map_one,
    map_zero, hA, hB, h0]

/-- **One singular point, a node, and bad reduction** for `v(q₀) > 0`: the reduction has `(0,0)` as
its unique singular point, `c₄ = 1` there (the tangent cone `y(y + x)` is split, two branches),
and the reduction is not good. -/
theorem frrTate_reduction_singular_iff (φ : PowerSeries ℤ →+* R)
    (hq : φ X ∈ IsLocalRing.maximalIdeal R) (x y : IsLocalRing.ResidueField R) :
    (((frrTateSpecial R (K := K) φ).reduction R).toAffine.Equation x y ∧
        ¬ ((frrTateSpecial R (K := K) φ).reduction R).toAffine.Nonsingular x y) ↔
      (x = 0 ∧ y = 0) := by
  rw [frrTate_reduction R φ hq]
  exact frrNodalCubic_singular_iff _ x y

theorem frrTate_not_isGoodReduction (φ : PowerSeries ℤ →+* R)
    (hq : φ X ∈ IsLocalRing.maximalIdeal R) :
    ¬ (frrTateSpecial R (K := K) φ).IsGoodReduction R := by
  intro h
  have h' := (WeierstrassCurve.isGoodReduction_iff_isElliptic_reduction R).mp h
  rw [frrTate_reduction R φ hq] at h'
  have := (frrNodalCubic (IsLocalRing.ResidueField R)).isUnit_Δ
  rw [frrNodalCubic_Δ] at this
  exact not_isUnit_zero this

end ArithCoh.Deligne.FRR
