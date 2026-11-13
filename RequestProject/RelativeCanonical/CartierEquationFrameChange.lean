import RequestProject.Vasiu.IdealSheafModuleFrames

/-! Literal original Cartier equations give unit changes and the same change
of the actual ideal-sheaf sections. Source preparation only until checked. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory nonZeroDivisors
namespace ArithCoh.RelativeCanonical

/-- No domain assumption is needed: regularity of the original equation
suffices to turn equality of the principal ideals into a unit change. -/
theorem regularCartierEquations_unit_change {R : Type*} [CommRing R]
    {t₁ t₂ : R} (ht₁ : t₁ ∈ nonZeroDivisors R)
    (h : Ideal.span {t₁} = Ideal.span {t₂}) :
    ∃ u : Rˣ, t₂ = (u : R) * t₁ := by
  have h₂ : t₂ ∈ Ideal.span {t₁} := by
    rw [h]; exact Ideal.mem_span_singleton_self t₂
  have h₁ : t₁ ∈ Ideal.span {t₂} := by
    rw [← h]; exact Ideal.mem_span_singleton_self t₁
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h₂
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp h₁
  have hzero : (v * u - 1) * t₁ = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hu, hv, sub_self]
  have hvu : v * u = 1 := sub_eq_zero.mp
    ((mem_nonZeroDivisors_iff_right.mp ht₁) (v * u - 1) hzero)
  refine ⟨Units.mkOfMulEqOne u v (by simpa only [mul_comm] using hvu), ?_⟩
  exact hu.symm

/-- The original generator section has exactly the original equation's
multiplier, as an equality in the actual ideal module sheaf. -/
theorem regularEquationSection_change {X : Scheme.{0}} (I : X.IdealSheafData)
    (U : X.affineOpens) (t₁ t₂ : Γ(X, U.1))
    (h₁ : I.ideal U = Ideal.span {t₁}) (h₂ : I.ideal U = Ideal.span {t₂})
    (u : Γ(X, U.1)) (hu : t₂ = u * t₁) :
    I.regularEquationSection U t₂ h₂ = u • I.regularEquationSection U t₁ h₁ := by
  apply (I.toModulesSectionsEquiv U).injective
  rw [map_smul]
  apply Subtype.ext
  change (I.toModulesSectionsEquiv U (I.regularEquationSection U t₂ h₂) : Γ(X, U.1)) =
    u * (I.toModulesSectionsEquiv U (I.regularEquationSection U t₁ h₁) : Γ(X, U.1))
  rw [I.toModulesSectionsEquiv_coe, I.toModulesSectionsEquiv_coe,
    I.toModulesι_regularEquationSection, I.toModulesι_regularEquationSection]
  exact hu

end ArithCoh.RelativeCanonical
