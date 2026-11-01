import RequestProject.Jorgenson.OmegaAdjKaehler.PointCotangent
import Mathlib.Tactic.Ring

/-! Exact comparison of point derivations in a genuine differential frame.
This is the one-dimensional tangent-space step in Jacobian nondegeneracy. -/
noncomputable section
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {k A F : Type*} [CommRing k] [CommRing A] [CommRing F]
  [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F]

/-- Every point derivative is its coordinate derivative times the evaluated
coefficient in the actual rank-one Kähler basis. -/
theorem pointDerivation_apply_eq_coordinate
    (b : Module.Basis (Fin 1) A (KaehlerDifferential k A))
    (φ : A) (hb : b 0 = KaehlerDifferential.D k A φ)
    (d : Derivation k A F) (a : A) :
    d a = algebraMap A F (b.repr (KaehlerDifferential.D k A a) 0) * d φ := by
  have h := b.sum_repr (KaehlerDifferential.D k A a)
  rw [Fin.sum_univ_one] at h
  calc
    d a = d.liftKaehlerDifferential (KaehlerDifferential.D k A a) :=
      (Derivation.liftKaehlerDifferential_comp_D d a).symm
    _ = _ := by
      conv_lhs => rw [← h]
      rw [map_smul, hb, Derivation.liftKaehlerDifferential_comp_D]
      simp only [Algebra.smul_def]

/-- Two actual point derivations satisfy the one-dimensional cross law.
No free normalization of either derivation occurs. -/
theorem pointDerivation_cross
    (b : Module.Basis (Fin 1) A (KaehlerDifferential k A))
    (φ : A) (hb : b 0 = KaehlerDifferential.D k A φ)
    (d₁ d₂ : Derivation k A F) (a : A) :
    d₁ a * d₂ φ = d₂ a * d₁ φ := by
  rw [pointDerivation_apply_eq_coordinate b φ hb d₁ a,
    pointDerivation_apply_eq_coordinate b φ hb d₂ a]
  ring

/-- Vanishing at one tangent-detecting function forces the point derivation
to vanish on every section. This supplies the annihilator injectivity step. -/
theorem pointDerivation_eq_zero_of_detecting_function [IsDomain F]
    (b : Module.Basis (Fin 1) A (KaehlerDifferential k A))
    (φ : A) (hb : b 0 = KaehlerDifferential.D k A φ)
    (d₀ d : Derivation k A F) (a : A) (ha : d₀ a ≠ 0) (hd : d a = 0) : d = 0 := by
  apply (derivation_eq_zero_iff_coordinate b φ hb d).2
  have h := pointDerivation_cross b φ hb d d₀ a
  rw [hd, zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left ha

end ArithCoh.Jorgenson.OmegaAdjKaehler
