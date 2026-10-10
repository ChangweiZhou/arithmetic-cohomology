import RequestProject.Parshin.LooseEnds.RingOrdDVR
import RequestProject.Parshin.PicardCanonicalPetri.LocalCokernel
import RequestProject.Parshin.IterationTwentyEight.PetriCokernel
import RequestProject.Parshin.PicardTheoremBFromStableModel.PetriCokernel

/-!
# Petri cokernels over a DVR: valuations, not abstract lengths

Discharges the "identification of `Ring.ord` with a DVR valuation" left open
in `PicardCanonicalPetri.LocalCokernel` and the simple-residue hypothesis of
`IterationTwentyEight.petri_power_length`.
-/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.LooseEnds

open IsDiscreteValuationRing

variable {R A K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup K] [Module R K]

/-- The Picard local Petri line quotient has length `2 v(s)`. -/
theorem petriLine_length_addVal (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : A →ₗ[R] K) (u : Rˣ) {s : R} (hs : s ≠ 0)
    (h : ∀ x, f (j x) = (u : R) * s^2 * e x) :
    Module.length R (K ⧸ LinearMap.range j) = 2 * addVal R s := by
  rw [PicardCanonicalPetri.petriLine_length e f j u s
    (mem_nonZeroDivisors_of_ne_zero hs) h, ord_eq_addVal R hs]

/-- The weighted Petri cokernel over a DVR has length `v(s)`. -/
theorem weighted_petri_length_addVal {s : R} (hs : s ≠ 0) :
    Module.length R (IterationTwentyOne.weightedDegreeTwo s ⧸
      LinearMap.range (IterationTwentyOne.weightedPetri s)) = addVal R s := by
  rw [IterationTwentyEight.petri_cokernel_length, ord_eq_addVal R hs]

/-- For a uniformizer power the weighted Petri index is exactly the exponent,
with no simple-module hypothesis. -/
theorem weighted_petri_uniformizer_pow {ϖ : R} (hϖ : Irreducible ϖ) (N : ℕ) :
    Module.length R (IterationTwentyOne.weightedDegreeTwo (ϖ^N) ⧸
      LinearMap.range (IterationTwentyOne.weightedPetri (ϖ^N))) = N := by
  rw [IterationTwentyEight.petri_cokernel_length, ord_uniformizer_pow R hϖ]

end ArithCoh.Parshin.LooseEnds

namespace ArithCoh.Parshin.LooseEnds
open IsDiscreteValuationRing
variable {R S T : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]

/-- Theorem B's transported Petri cokernel has length `2 v(s)` as a valuation. -/
theorem actual_petri_cokernel_addVal {s : R} (hs : s ≠ 0) (μ : S →ₗ[R] T)
    (a : S ≃ₗ[R] PicardXLH.PetriCoordinates R) (b : T ≃ₗ[R] PicardXLH.PetriCoordinates R)
    (h : ∀ x, b (μ x) = PicardXLH.petriMul s (a x)) :
    Module.length R (T ⧸ LinearMap.range μ) = 2 * addVal R s := by
  rw [PicardTheoremBFromStableModel.actual_petri_cokernel_length s μ a b h]
  change 2 * Ring.ord R s = _
  rw [ord_eq_addVal R hs]

end ArithCoh.Parshin.LooseEnds
