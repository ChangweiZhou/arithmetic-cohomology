module

public import RequestProject.SerreLambda.CommonTwistCechComparison
public import RequestProject.PNSerreDuality.S3BKProjective

/-! Projectivity and upper boundedness of the actual common Laurent total. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Finset ArithCoh.CechSys ArithCoh.Laurent
open AlgebraicGeometry ArithCoh.Projective ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (hN : 0 < N)

/-- The actual, untruncated common finite-twist Laurent total has projective terms. -/
theorem commonTwistTotalCech_projective (k : ℤ) :
    CategoryTheory.Projective ((commonTwistTotalCech R N F G f hN).X k) := by
  change CategoryTheory.Projective
    (ModuleCat.of R (totTerm (commonTwistPolyData R N F G f hN) (allSlots (commonTwistPolyData R N F G f hN)) k))
  infer_instance

/-- All common finite-twist columns are nonpositive, and all Čech degrees are at most `N`. -/
theorem commonTwistTotalCech_isStrictlyLE : (commonTwistTotalCech R N F G f hN).IsStrictlyLE (N : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro k hk
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro x
  apply Subtype.ext
  funext j l
  by_cases hl : l < commonTwistRank R N F G f j
  · have hj : j ≤ 0 := by
      by_contra hj
      simp [commonTwistRank, hj] at hl
    exact eq_zero_of_mem_laurentTerm_gt ((x.property j l).1 hl) (by omega)
  · exact (x.property j l).2 hl

/-- The genuine common finite-twist Laurent resolution total is K-projective over the base ring. -/
theorem commonTwistTotalCech_kProjective : (commonTwistTotalCech R N F G f hN).IsKProjective := by
  letI := commonTwistTotalCech_isStrictlyLE R N F G f hN
  letI (k : ℤ) := commonTwistTotalCech_projective R N F G f hN k
  exact CochainComplex.isKProjective_of_projective (commonTwistTotalCech R N F G f hN) N

end ArithCoh.SerreLambda
