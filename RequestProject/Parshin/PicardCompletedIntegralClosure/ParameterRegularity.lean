import RequestProject.Parshin.PicardInvariantNormalization2.CoordinateRegularity

/-!
# Regularity of the smoothing parameter in the *actual* completed node

No normality, completeness, principal ideal, nonzero residue-characteristic,
or scheme-level claim is used.  These facts are prerequisites for the
relative-flatness and completed normalization interfaces.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardCompletedIntegralClosure

open PicardToricIntegration PicardInvariantNormalization2

variable {R : Type*} [CommRing R] [IsDomain R]

/-- For nonzero `s`, the element `s = U*V` is a nonzerodivisor in the
genuine bivariate-power-series quotient. This is characteristic-free. -/
theorem completed_node_parameter_regular (s : R) (hs : s ≠ 0) :
    IsLeftRegular (algebraMap R (SeriesNode s) s) := by
  have hrs : IsLeftRegular s := fun _ _ h => mul_left_cancel₀ hs h
  rw [← series_node_relation s]
  exact (seriesU_regular s hrs).mul (seriesV_regular s hrs)

/-- The smoothing parameter remains nonzero in the completed node without
assuming that the completed node is a domain. -/
theorem completed_node_parameter_ne_zero (s : R) (hs : s ≠ 0) :
    algebraMap R (SeriesNode s) s ≠ 0 := by
  have hr := completed_node_parameter_regular s hs
  intro h
  have he : (0 : SeriesNode s) = 1 := hr (by simp [h])
  exact zero_ne_one he

/-- Multiplication by every positive power of the smoothing parameter is
injective. In particular, the `s^4` conductor denominator is regular. -/
theorem completed_node_parameter_power_regular (s : R) (hs : s ≠ 0)
    (n : ℕ) :
    IsLeftRegular ((algebraMap R (SeriesNode s) s)^n) :=
  (completed_node_parameter_regular s hs).pow n

end ArithCoh.Parshin.PicardCompletedIntegralClosure
