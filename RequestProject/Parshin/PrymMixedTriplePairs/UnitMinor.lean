import RequestProject.Parshin.PrymMixedTriplePairs.Matrix

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymMixedTriplePairs
open PrymTriple
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
/-- Only the displayed five factors matter. No external/external separation
or pair-depth bound occurs in the hypotheses. -/
theorem stable_minor_isUnit (r : R) (hr0 : r≠0) (hr : ¬IsUnit r)
    (b : Fin 8 → R) (h23 : IsUnit (b 1-b 2))
    (h6 : IsUnit (b 5)) (h7 : IsUnit (b 6)) (h8 : IsUnit (b 7)) :
    IsUnit (stableMinor r b).det := by
  rw [stable_minor_determinant r hr0 b]
  exact ((((h23.neg.mul (scaled_sub_unit r _ _ hr h6)).mul
    (scaled_sub_unit r _ _ hr h7)).mul (scaled_sub_unit r _ _ hr h8)).mul
    (scaled_sub_unit r _ _ hr h6))

theorem packet_surjective (r : R) (hr0 : r≠0) (hr : ¬IsUnit r)
    (b : Fin 8 → R) (h23 : IsUnit (b 1-b 2))
    (h6 : IsUnit (b 5)) (h7 : IsUnit (b 6)) (h8 : IsUnit (b 7)) :
    Function.Surjective (packet r b).mulVec :=
  PrymUniversal.surjective_of_unit_minor _ selectedColumns
    (stable_minor_isUnit r hr0 hr b h23 h6 h7 h8)

theorem packet_cokernel_zero (r : R) (hr0 : r≠0) (hr : ¬IsUnit r)
    (b : Fin 8 → R) (h23 : IsUnit (b 1-b 2))
    (h6 : IsUnit (b 5)) (h7 : IsUnit (b 6)) (h8 : IsUnit (b 7)) :
    Subsingleton ((Fin 6 → R) ⧸ LinearMap.range (packet r b).mulVecLin) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  exact LinearMap.range_eq_top.mpr (packet_surjective r hr0 hr b h23 h6 h7 h8)

theorem packet_minorIdeal_top (r : R) (hr0 : r≠0) (hr : ¬IsUnit r)
    (b : Fin 8 → R) (h23 : IsUnit (b 1-b 2))
    (h6 : IsUnit (b 5)) (h7 : IsUnit (b 6)) (h8 : IsUnit (b 7)) :
    Envelope.minorIdeal (packet r b) = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span (Set.mem_range.mpr ⟨selectedColumns,rfl⟩))
  exact stable_minor_isUnit r hr0 hr b h23 h6 h7 h8
end ArithCoh.Parshin.PrymMixedTriplePairs
