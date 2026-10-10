import RequestProject.Parshin.PicardNodeWeierstrass.Transport
import RequestProject.Parshin.PicardNodeWeierstrass.AdicIdeal
import Mathlib.RingTheory.AdicCompletion.Noetherian
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardNodeWeierstrass
open PicardToricIntegration
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsPrincipalIdealRing R]
/-- Separation is automatic for the actual local noetherian coefficient ring;
it is not an extra normalization hypothesis. -/
theorem coefficient_adic_separated :
    IsHausdorff (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R) := inferInstance
/-- Only existence of limits remains: no separate Hausdorff certificate is
needed to obtain the actual completed-node domain. -/
theorem completed_node_domain_of_precomplete (s : R) (hs : s ≠ 0)
    (hm : s ∈ IsLocalRing.maximalIdeal R) (hchar : (2 : R) ≠ 0)
    [IsPrecomplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R)] :
    IsDomain (SeriesNode s) := by
  letI : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R) :=
    { toIsHausdorff := coefficient_adic_separated
      toIsPrecomplete := inferInstance }
  exact completed_node_domain s hs hm hchar
end ArithCoh.Parshin.PicardNodeWeierstrass
