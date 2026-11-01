import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-! Point derivations on a smooth curve are determined by a genuine
coordinate differential frame. The target may be a residue field or any
module; no identification with the arithmetic adjunction line is assumed. -/
noncomputable section
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {k A V : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]

/-- Equality on the actual coordinate implies equality on every section
when its differential is a basis of the actual Kähler module. -/
theorem derivation_ext_of_coordinate_basis
    (b : Module.Basis (Fin 1) A (KaehlerDifferential k A))
    (φ : A) (hb : b 0 = KaehlerDifferential.D k A φ)
    (d₁ d₂ : Derivation k A V) (h : d₁ φ = d₂ φ) : d₁ = d₂ := by
  have he : d₁.liftKaehlerDifferential = d₂.liftKaehlerDifferential := by
    apply b.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [hb, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact h
  ext a
  have := LinearMap.congr_fun he (KaehlerDifferential.D k A a)
  simpa only [Derivation.liftKaehlerDifferential_comp_D] using this

/-- The coordinate detects whether an actual point derivation is zero. -/
theorem derivation_eq_zero_iff_coordinate
    (b : Module.Basis (Fin 1) A (KaehlerDifferential k A))
    (φ : A) (hb : b 0 = KaehlerDifferential.D k A φ)
    (d : Derivation k A V) : d = 0 ↔ d φ = 0 := by
  constructor
  · intro h
    rw [h]
    rfl
  · exact fun h => derivation_ext_of_coordinate_basis b φ hb d 0 h

end ArithCoh.Jorgenson.OmegaAdjKaehler
