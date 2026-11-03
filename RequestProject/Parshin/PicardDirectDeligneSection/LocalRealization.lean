import RequestProject.Parshin.PicardDirectDeligneSection.LocalOrder

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardDirectDeligneSection
variable {R M K : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup K] [Module R K]

/-- The order is that of the constructed tensor section's frame coordinate. -/
theorem direct_section_order (e : M ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : M →ₗ[R] K) (v u : Rˣ) (s : R) (hs : s∈nonZeroDivisors R)
    (hj : ∀ x,f (j x)=(v:R)*s^2*e x) :
    Ring.ord R (cubeFrame f (directSection j (localSigma e u s)))=9*Ring.ord R s := by
  rw [direct_section_coefficient e f j v u s hj]
  exact direct_coefficient_order v u s hs

lemma direct_coefficient_unit (v u : Rˣ) (s : R) (hs : IsUnit s) :
    IsUnit ((v:R)^3*(u:R)*s^9) :=
  ((v.isUnit.pow 3).mul u.isUnit).mul (hs.pow 9)

theorem direct_section_unit_coordinate (e : M ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : M →ₗ[R] K) (v u : Rˣ) (s : R) (hs : IsUnit s)
    (hj : ∀ x,f (j x)=(v:R)*s^2*e x) :
    IsUnit (cubeFrame f (directSection j (localSigma e u s))) := by
  rw [direct_section_coefficient e f j v u s hj]
  exact direct_coefficient_unit v u s hs

theorem direct_section_nonzero [IsDomain R] (e : M ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : M →ₗ[R] K) (v u : Rˣ) (s : R) (hs : s≠0)
    (hj : ∀ x,f (j x)=(v:R)*s^2*e x) :
    directSection j (localSigma e u s)≠0 := by
  intro hz
  have h := direct_section_coefficient e f j v u s hj
  rw [hz,map_zero] at h
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 v.ne_zero) u.ne_zero)
    (pow_ne_zero 9 hs)) h.symm

end ArithCoh.Parshin.PicardDirectDeligneSection
