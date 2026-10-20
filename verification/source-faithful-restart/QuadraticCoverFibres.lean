import QuadraticCoverCharts
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.UnramifiedQuadraticCover

universe u v
variable {R : Type u} [CommRing R] (f g y : R)
variable {Ω : Type v} [Field Ω] [Algebra R Ω]

lemma fibre_s_sq (φ : Cover f g y →ₐ[R] Ω) :
    φ (s f g y) ^ 2 = algebraMap R Ω f := by rw [← map_pow, s_sq, φ.commutes]

lemma fibre_t_sq (φ : Cover f g y →ₐ[R] Ω) :
    φ (t f g y) ^ 2 = algebraMap R Ω g := by rw [← map_pow, t_sq, φ.commutes]

lemma base_nonzero (hfg : IsCoprime f g) :
    algebraMap R Ω f ≠ 0 ∨ algebraMap R Ω g ≠ 0 := by
  by_contra h
  push Not at h
  have hc := hfg.map (algebraMap R Ω)
  rw [h.1, h.2] at hc
  exact not_isCoprime_zero_zero hc

lemma fibre_nonzero (hfg : IsCoprime f g) (φ : Cover f g y →ₐ[R] Ω) :
    φ (s f g y) ≠ 0 ∨ φ (t f g y) ≠ 0 := by
  rcases base_nonzero f g hfg (Ω := Ω) with hf | hg
  · left
    intro h
    apply hf
    rw [← fibre_s_sq f g y φ, h, zero_pow two_ne_zero]
  · right
    intro h
    apply hg
    rw [← fibre_t_sq f g y φ, h, zero_pow two_ne_zero]

/-- Any two points in a geometric fibre differ by the covering involution. -/
lemma fibre_eq_or_involution (hfg : IsCoprime f g) (φ ψ : Cover f g y →ₐ[R] Ω) :
    ψ = φ ∨ ψ = φ.comp (involution f g y).toAlgHom := by
  rcases fibre_nonzero f g y hfg φ with hs | ht
  · have hsq : ψ (s f g y) ^ 2 = φ (s f g y) ^ 2 :=
      (fibre_s_sq f g y ψ).trans (fibre_s_sq f g y φ).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left
      exact (hom_ext_of_unit_s f g y (isUnit_iff_ne_zero.mpr hs) h.symm).symm
    · right
      apply hom_ext_of_unit_s f g y
      · exact isUnit_iff_ne_zero.mpr (h ▸ neg_ne_zero.mpr hs)
      · simpa using h
  · have hsq : ψ (t f g y) ^ 2 = φ (t f g y) ^ 2 :=
      (fibre_t_sq f g y ψ).trans (fibre_t_sq f g y φ).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left
      exact (hom_ext_of_unit_t f g y (isUnit_iff_ne_zero.mpr ht) h.symm).symm
    · right
      apply hom_ext_of_unit_t f g y
      · exact isUnit_iff_ne_zero.mpr (h ▸ neg_ne_zero.mpr ht)
      · simpa using h

lemma fibre_involution_ne (h2 : (2 : Ω) ≠ 0) (hfg : IsCoprime f g)
    (φ : Cover f g y →ₐ[R] Ω) : φ.comp (involution f g y).toAlgHom ≠ φ := by
  intro h
  have hs : -(φ (s f g y)) = φ (s f g y) := by
    simpa using AlgHom.congr_fun h (s f g y)
  have ht : -(φ (t f g y)) = φ (t f g y) := by
    simpa using AlgHom.congr_fun h (t f g y)
  have hs0 : φ (s f g y) = 0 := by
    exact (mul_eq_zero.mp (show (2 : Ω) * φ (s f g y) = 0 by linear_combination -hs)).resolve_left h2
  have ht0 : φ (t f g y) = 0 := by
    exact (mul_eq_zero.mp (show (2 : Ω) * φ (t f g y) = 0 by linear_combination -ht)).resolve_left h2
  rcases fibre_nonzero f g y hfg φ with hs' | ht'
  exacts [hs' hs0, ht' ht0]

def fibreOfRoot (hy : y ^ 2 = f * g) (a : Ω) (ha : a ^ 2 = algebraMap R Ω f)
    (ha0 : a ≠ 0) : Cover f g y →ₐ[R] Ω :=
  lift f g y a (algebraMap R Ω y / a) ha (by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 ha0), ha, ← map_pow, hy, map_mul]
    ring) (by field_simp)

/-- There is a point above every geometric base point; no nonemptiness of
the fibre is assumed. -/
lemma fibre_nonempty [IsAlgClosed Ω] (hy : y ^ 2 = f * g) (hfg : IsCoprime f g) :
    Nonempty (Cover f g y →ₐ[R] Ω) := by
  rcases base_nonzero f g hfg (Ω := Ω) with hf | hg
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R Ω f) (n := 2) (by decide)
    have ha0 : a ≠ 0 := by intro h; apply hf; rw [← ha, h, zero_pow two_ne_zero]
    exact ⟨fibreOfRoot f g y hy a ha ha0⟩
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R Ω g) (n := 2) (by decide)
    have ha0 : a ≠ 0 := by intro h; apply hg; rw [← ha, h, zero_pow two_ne_zero]
    exact ⟨(fibreOfRoot g f y (hy.trans (mul_comm f g)) a ha ha0).comp
      (swap f g y).toAlgHom⟩

/-- The actual geometric fibre has exactly two distinct points. -/
lemma fibre_exactly_two [IsAlgClosed Ω] (hy : y ^ 2 = f * g) (hfg : IsCoprime f g)
    (h2 : (2 : Ω) ≠ 0) :
    ∃ φ ψ : Cover f g y →ₐ[R] Ω, φ ≠ ψ ∧ ∀ χ, χ = φ ∨ χ = ψ := by
  obtain ⟨φ⟩ := fibre_nonempty f g y (Ω := Ω) hy hfg
  exact ⟨φ, φ.comp (involution f g y).toAlgHom,
    (fibre_involution_ne f g y h2 hfg φ).symm, fibre_eq_or_involution f g y hfg φ⟩

end Iut.SourceFaithful.UnramifiedQuadraticCover
