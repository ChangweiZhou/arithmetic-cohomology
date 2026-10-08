import RequestProject.Parshin.PrymFixedModelRealization.BasepointCoordinates

/-! The eight distinct geometric basepoints are the roots of the frozen
octavic. Their number and local parameter condition are conclusions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace ArithCoh.Parshin.PrymFixedModelRealization.Basepoints
open Polynomial
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

theorem branch_natDegree : (branch (K := K)).natDegree = 8 := by
  unfold branch
  compute_degree!

theorem branch_separable : (branch (K := K)).Separable := by
  classical
  rw [Polynomial.separable_def, ← EuclideanDomain.gcd_isUnit_iff]
  by_contra h
  have hdegree : (EuclideanDomain.gcd (branch (K := K)) branch.derivative).degree ≠ 0 := by
    simpa only [Polynomial.isUnit_iff_degree_eq_zero] using h
  obtain ⟨a, ha⟩ := (IsAlgClosed.splits (EuclideanDomain.gcd (branch (K := K)) branch.derivative)).exists_eval_eq_zero hdegree
  have hb : (branch (K := K)).eval a = 0 := by
    obtain ⟨d, hd⟩ := EuclideanDomain.gcd_dvd_left (branch (K := K)) branch.derivative
    rw [hd, eval_mul, ha, zero_mul]
  have hd : (branch (K := K)).derivative.eval a = 0 := by
    obtain ⟨d, hd⟩ := EuclideanDomain.gcd_dvd_right (branch (K := K)) branch.derivative
    rw [hd, eval_mul, ha, zero_mul]
  exact rootSlope_eval_ne_zero a hb (by rwa [rootSlope_eval])

abbrev GeometricBasepoints := ↥((branch (K := K)).rootSet K)

theorem geometricBasepoints_card : Fintype.card (GeometricBasepoints (K := K)) = 8 := by
  rw [Polynomial.card_rootSet_eq_natDegree branch_separable]
  · exact branch_natDegree
  · simpa only [Polynomial.map_id, Algebra.algebraMap_self] using IsAlgClosed.splits (branch (K := K))

theorem geometricBasepoint_root (a : GeometricBasepoints (K := K)) :
    (branch (K := K)).eval a.val = 0 := by
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_id, Algebra.algebraMap_self]
    using Polynomial.aeval_eq_zero_of_mem_rootSet a.property

/-- All eight geometric basepoints have the regular parameter pair
required by the blow-up pencil. No transversality input remains here. -/
theorem all_eight_regular_parameters (a : GeometricBasepoints (K := K)) :
    RegularPencilPair (localQ a.val (geometricBasepoint_root a))
      (localW a.val (geometricBasepoint_root a)) ∧
      IsLocalRing.maximalIdeal (LocalSurface a.val (geometricBasepoint_root a)) =
        Ideal.span {localQ a.val (geometricBasepoint_root a), localW a.val (geometricBasepoint_root a)} :=
  basepoint_regular_parameters a.val (geometricBasepoint_root a)

end ArithCoh.Parshin.PrymFixedModelRealization.Basepoints
