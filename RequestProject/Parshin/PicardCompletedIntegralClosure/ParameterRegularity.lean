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
theorem completed_node_parameter_ne_zero (s : R) (hs : s ≠ 0)
    [Nontrivial (SeriesNode s)] :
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

/-- Every coefficient-ring divisor of the smoothing parameter acts regularly
on the actual completed node.  Over a DVR, applying this to a uniformizer
supplies the torsion-free step needed for relative flatness. -/
theorem completed_node_divisor_regular (s : R) (hs : s ≠ 0)
    (r : R) (hr : r ∣ s) :
    IsLeftRegular (algebraMap R (SeriesNode s) r) := by
  obtain ⟨u, hu⟩ := hr
  have hreg := completed_node_parameter_regular s hs
  have hmap : (algebraMap R (SeriesNode s)) s =
      (algebraMap R (SeriesNode s)) r *
        (algebraMap R (SeriesNode s)) u := by
    calc
      (algebraMap R (SeriesNode s)) s =
          (algebraMap R (SeriesNode s)) (r*u) :=
        congrArg (algebraMap R (SeriesNode s)) hu
      _ = _ := map_mul (algebraMap R (SeriesNode s)) r u
  intro x y h
  change (algebraMap R (SeriesNode s)) r * x =
    (algebraMap R (SeriesNode s)) r * y at h
  apply hreg
  rw [hmap]
  calc
    ((algebraMap R (SeriesNode s)) r *
      (algebraMap R (SeriesNode s)) u) * x =
        (algebraMap R (SeriesNode s)) u *
          ((algebraMap R (SeriesNode s)) r * x) := by ring
    _ = (algebraMap R (SeriesNode s)) u *
          ((algebraMap R (SeriesNode s)) r * y) :=
      congrArg (fun z : SeriesNode s =>
        (algebraMap R (SeriesNode s)) u * z) h
    _ = ((algebraMap R (SeriesNode s)) r *
      (algebraMap R (SeriesNode s)) u) * y := by ring

end ArithCoh.Parshin.PicardCompletedIntegralClosure
