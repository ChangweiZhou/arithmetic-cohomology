import RequestProject.Parshin.PicardCompletedIntegralClosure.Conductor
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedIntegralClosure
open PicardToricIntegration PicardInvariantNormalization PicardNormalizationClosure
variable {R : Type*} [CommRing R]
local instance nodeBaseAlgebra (s : R) : Algebra (SeriesNode (s^3)) (SeriesNode s) :=
  (completedBaseMap s).toAlgebra

/-- A subalgebra containing U squared and V cubed contains s^4 times every
completed node element. This uses the actual all-series five-generator theorem. -/
theorem node_conductor (s : R)
    (N : Subalgebra (SeriesNode (s^3)) (SeriesNode s))
    (hu : seriesU s ^ 2 ∈ N) (hv : seriesV s ^ 3 ∈ N) :
    ∀ x : SeriesNode s, algebraMap R (SeriesNode s) s ^ 4 * x ∈ N := by
  have hs : algebraMap R (SeriesNode s) s ∈ N := by
    rw [← completedBaseMap_scalar s s]
    exact N.algebraMap_mem _
  have hh := conductor_identities (seriesU s) (seriesV s)
    (algebraMap R (SeriesNode s) s) (series_node_relation s)
  have hu4 : seriesU s ^ 4 ∈ N := by
    convert N.pow_mem hu 2 using 1 <;> ring
  apply conductor_of_generators s N.toSubmodule
  intro i
  fin_cases i
  · simpa [generators] using N.pow_mem hs 4
  · have he : algebraMap R (SeriesNode s) s ^ 4 * seriesU s =
        algebraMap R (SeriesNode s) s * (seriesV s ^ 3 * seriesU s ^ 4) := by
      rw [← hh.1]
      ring
    simpa [generators, he] using N.mul_mem hs (N.mul_mem hv hu4)
  · simpa [generators] using N.mul_mem (N.pow_mem hs 4) hu
  · have he : algebraMap R (SeriesNode s) s ^ 4 * seriesV s =
        algebraMap R (SeriesNode s) s ^ 2 * (seriesV s ^ 3 * seriesU s ^ 2) := by
      rw [← hh.2.1]
      ring
    simpa [generators, he] using N.mul_mem (N.pow_mem hs 2) (N.mul_mem hv hu)
  · change algebraMap R (SeriesNode s) s ^ 4 * seriesV s ^ 2 ∈ N
    rw [hh.2.2]
    have hv6 : seriesV s ^ 6 ∈ N := by
      convert N.pow_mem hv 2 using 1 <;> ring
    exact N.mul_mem hv6 hu4
end ArithCoh.Parshin.PicardCompletedIntegralClosure
