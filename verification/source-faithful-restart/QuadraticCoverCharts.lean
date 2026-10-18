import UnramifiedQuadraticCover
import Mathlib.RingTheory.Coprime.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Polynomial
namespace Iut.SourceFaithful.UnramifiedQuadraticCover

universe u
variable {R : Type u} [CommRing R] (f g y : R)

lemma hom_ext_of_unit_s {A : Type*} [CommRing A] [Algebra R A]
    {φ ψ : Cover f g y →ₐ[R] A} (hu : IsUnit (φ (s f g y)))
    (hs : φ (s f g y) = ψ (s f g y)) : φ = ψ := by
  apply hom_ext f g y hs
  apply hu.mul_left_cancel
  calc
    φ (s f g y) * φ (t f g y) = algebraMap R A y := by rw [← map_mul, s_mul_t, φ.commutes]
    _ = φ (s f g y) * ψ (t f g y) := by rw [hs, ← map_mul, s_mul_t, ψ.commutes]

lemma hom_ext_of_unit_t {A : Type*} [CommRing A] [Algebra R A]
    {φ ψ : Cover f g y →ₐ[R] A} (hu : IsUnit (φ (t f g y)))
    (ht : φ (t f g y) = ψ (t f g y)) : φ = ψ := by
  apply hom_ext f g y _ ht
  apply hu.mul_right_cancel
  calc
    φ (s f g y) * φ (t f g y) = algebraMap R A y := by rw [← map_mul, s_mul_t, φ.commutes]
    _ = ψ (s f g y) * φ (t f g y) := by rw [ht, ← map_mul, s_mul_t, ψ.commutes]

/-- The standard étale chart adjoining an invertible square root of `f`. -/
def chart (h2 : IsUnit (2 : R)) : StandardEtalePair R where
  f := X ^ 2 - C f
  monic_f := monic_X_pow_sub_C _ two_ne_zero
  g := X
  cond := by
    refine ⟨C (↑h2.unit⁻¹ : R), 0, 1, ?_⟩
    have h : (2 : R) * (↑h2.unit⁻¹ : R) = 1 := by
      simpa only [h2.unit_spec] using Units.mul_inv h2.unit
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, add_zero, C_ofNat]
    calc
      2 * X * C (↑h2.unit⁻¹ : R) = C (2 * (↑h2.unit⁻¹ : R)) * X := by
        simp only [map_mul, map_ofNat]; ring
      _ = X := by rw [h, C_1, one_mul]

variable (h2 : IsUnit (2 : R))

lemma chart_root_sq : (chart f h2).X ^ 2 = algebraMap R (chart f h2).Ring f := by
  have h := (chart f h2).hasMap_X.1
  simpa [chart, StandardEtalePair.HasMap, sub_eq_zero] using h

lemma chart_root_unit : IsUnit (chart f h2).X := by
  simpa [chart] using (chart f h2).hasMap_X.2

def chartRootUnit : (chart f h2).Ringˣ := (chart_root_unit f h2).unit

@[simp] lemma chartRootUnit_val : (chartRootUnit f h2 : (chart f h2).Ring) = (chart f h2).X :=
  (chart_root_unit f h2).unit_spec

def toChart (hy : y ^ 2 = f * g) : Cover f g y →ₐ[R] (chart f h2).Ring :=
  lift f g y (chart f h2).X
    (algebraMap R (chart f h2).Ring y * (↑(chartRootUnit f h2)⁻¹ : (chart f h2).Ring))
    (chart_root_sq f h2) (by
      rw [mul_pow, ← map_pow, hy, map_mul, ← chart_root_sq f h2]
      calc
        ((chart f h2).X ^ 2 * algebraMap R (chart f h2).Ring g) *
            (↑(chartRootUnit f h2)⁻¹ : (chart f h2).Ring) ^ 2 =
          algebraMap R (chart f h2).Ring g *
            (((chartRootUnit f h2 : (chart f h2).Ring) * ↑(chartRootUnit f h2)⁻¹) ^ 2) := by
              rw [chartRootUnit_val]; ring
        _ = algebraMap R (chart f h2).Ring g := by rw [Units.mul_inv, one_pow, mul_one])
    (by
      rw [← chartRootUnit_val]
      rw [mul_left_comm, Units.mul_inv, mul_one])

@[simp] lemma toChart_s (hy : y ^ 2 = f * g) :
    toChart f g y h2 hy (s f g y) = (chart f h2).X := by simp [toChart]

abbrev AwayF := Localization.Away (algebraMap R (Cover f g y) f)
abbrev AwayG := Localization.Away (algebraMap R (Cover f g y) g)

lemma away_s_unit : IsUnit (algebraMap (Cover f g y) (AwayF f g y) (s f g y)) := by
  apply (isUnit_pow_iff two_ne_zero).mp
  rw [← map_pow, s_sq]
  exact IsLocalization.Away.algebraMap_isUnit _

lemma away_t_unit : IsUnit (algebraMap (Cover f g y) (AwayG f g y) (t f g y)) := by
  apply (isUnit_pow_iff two_ne_zero).mp
  rw [← map_pow, t_sq]
  exact IsLocalization.Away.algebraMap_isUnit _

def awayToChart (hy : y ^ 2 = f * g) : AwayF f g y →ₐ[R] (chart f h2).Ring :=
  IsLocalization.Away.liftAlgHom (algebraMap R (Cover f g y) f)
    (f := toChart f g y h2 hy) (by
      rw [AlgHom.commutes, ← chart_root_sq f h2]
      exact (chart_root_unit f h2).pow 2)

@[simp] lemma awayToChart_map (hy : y ^ 2 = f * g) (a : Cover f g y) :
    awayToChart f g y h2 hy (algebraMap (Cover f g y) (AwayF f g y) a) =
      toChart f g y h2 hy a := by simp [awayToChart]

def chartToAway : (chart f h2).Ring →ₐ[R] AwayF f g y :=
  (chart f h2).lift (algebraMap (Cover f g y) (AwayF f g y) (s f g y)) ⟨by
    simp only [chart, map_sub, map_pow, aeval_X, aeval_C]
    rw [← map_pow, s_sq, IsScalarTower.algebraMap_apply R (Cover f g y) (AwayF f g y), sub_self],
    by simpa [chart] using away_s_unit f g y⟩

@[simp] lemma chartToAway_root : chartToAway f g y h2 (chart f h2).X =
    algebraMap (Cover f g y) (AwayF f g y) (s f g y) := by simp [chartToAway]

def equivAwayF (hy : y ^ 2 = f * g) : AwayF f g y ≃ₐ[R] (chart f h2).Ring :=
  AlgEquiv.ofAlgHom (awayToChart f g y h2 hy) (chartToAway f g y h2)
    ((chart f h2).hom_ext (by simp)) (by
      apply IsLocalization.algHom_ext (Submonoid.powers (algebraMap R (Cover f g y) f))
      apply hom_ext_of_unit_s f g y
      · change IsUnit (chartToAway f g y h2 (awayToChart f g y h2 hy
          (algebraMap (Cover f g y) (AwayF f g y) (s f g y))))
        rw [awayToChart_map, toChart_s, chartToAway_root]
        exact away_s_unit f g y
      · change chartToAway f g y h2 (awayToChart f g y h2 hy
          (algebraMap (Cover f g y) (AwayF f g y) (s f g y))) = _
        rw [awayToChart_map, toChart_s, chartToAway_root]
        rfl)

lemma awayF_etale (h2 : IsUnit (2 : R)) (hy : y ^ 2 = f * g) : Algebra.Etale R (AwayF f g y) :=
  Algebra.Etale.of_equiv (equivAwayF f g y h2 hy).symm

def toChartG (hy : y ^ 2 = f * g) : Cover f g y →ₐ[R] (chart g h2).Ring :=
  (toChart g f y h2 (hy.trans (mul_comm f g))).comp (swap f g y).toAlgHom

@[simp] lemma toChartG_t (hy : y ^ 2 = f * g) :
    toChartG f g y h2 hy (t f g y) = (chart g h2).X := by simp [toChartG]

def awayGToChart (hy : y ^ 2 = f * g) : AwayG f g y →ₐ[R] (chart g h2).Ring :=
  IsLocalization.Away.liftAlgHom (algebraMap R (Cover f g y) g)
    (f := toChartG f g y h2 hy) (by
      rw [AlgHom.commutes, ← chart_root_sq g h2]
      exact (chart_root_unit g h2).pow 2)

@[simp] lemma awayGToChart_map (hy : y ^ 2 = f * g) (a : Cover f g y) :
    awayGToChart f g y h2 hy (algebraMap (Cover f g y) (AwayG f g y) a) =
      toChartG f g y h2 hy a := by simp [awayGToChart]

def chartGToAway : (chart g h2).Ring →ₐ[R] AwayG f g y :=
  (chart g h2).lift (algebraMap (Cover f g y) (AwayG f g y) (t f g y)) ⟨by
    simp only [chart, map_sub, map_pow, aeval_X, aeval_C]
    rw [← map_pow, t_sq, IsScalarTower.algebraMap_apply R (Cover f g y) (AwayG f g y), sub_self],
    by simpa [chart] using away_t_unit f g y⟩

@[simp] lemma chartGToAway_root : chartGToAway f g y h2 (chart g h2).X =
    algebraMap (Cover f g y) (AwayG f g y) (t f g y) := by simp [chartGToAway]

def equivAwayG (hy : y ^ 2 = f * g) : AwayG f g y ≃ₐ[R] (chart g h2).Ring :=
  AlgEquiv.ofAlgHom (awayGToChart f g y h2 hy) (chartGToAway f g y h2)
    ((chart g h2).hom_ext (by simp)) (by
      apply IsLocalization.algHom_ext (Submonoid.powers (algebraMap R (Cover f g y) g))
      apply hom_ext_of_unit_t f g y
      · change IsUnit (chartGToAway f g y h2 (awayGToChart f g y h2 hy
          (algebraMap (Cover f g y) (AwayG f g y) (t f g y))))
        rw [awayGToChart_map, toChartG_t, chartGToAway_root]
        exact away_t_unit f g y
      · change chartGToAway f g y h2 (awayGToChart f g y h2 hy
          (algebraMap (Cover f g y) (AwayG f g y) (t f g y))) = _
        rw [awayGToChart_map, toChartG_t, chartGToAway_root]
        rfl)

lemma awayG_etale (h2 : IsUnit (2 : R)) (hy : y ^ 2 = f * g) : Algebra.Etale R (AwayG f g y) :=
  Algebra.Etale.of_equiv (equivAwayG f g y h2 hy).symm

/-- The cover is étale on the entire affine base, including the locus `f = 0`.
The coprimality assumption states precisely that the two charts cover it. -/
lemma etale (h2 : IsUnit (2 : R)) (hy : y ^ 2 = f * g) (hfg : IsCoprime f g) :
    Algebra.Etale R (Cover f g y) := by
  apply RingHom.etale_algebraMap.mp
  apply RingHom.Etale.ofLocalizationSpanTarget (algebraMap R (Cover f g y))
    {algebraMap R (Cover f g y) f, algebraMap R (Cover f g y) g}
  · rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    obtain ⟨a, b, hab⟩ := hfg.map (algebraMap R (Cover f g y))
    exact ⟨a, b, hab⟩
  · rintro ⟨r, hr⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · haveI := awayF_etale f g y h2 hy
      change (algebraMap R (AwayF f g y)).Etale
      exact RingHom.etale_algebraMap.mpr inferInstance
    · haveI := awayG_etale f g y h2 hy
      change (algebraMap R (AwayG f g y)).Etale
      exact RingHom.etale_algebraMap.mpr inferInstance

end Iut.SourceFaithful.UnramifiedQuadraticCover
