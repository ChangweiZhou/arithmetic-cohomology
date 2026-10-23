module

public import RequestProject.PNSerreDuality.S3BAffineRows
public import RequestProject.PNSerreDuality.TwistSumCechLaurentEquiv
public import RequestProject.PNSerreDuality.ConcentratedTerms

/-! The genuine S3B affine section rows, assembled in each fixed Čech degree. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- The actual presentation is onto on cochains in each fixed Čech degree. -/
theorem s3bPresentation_cochains_surjective (j q : ℕ) :
    Function.Surjective (moduleCechLinearMap (resolutionπ R N F j) q) := by
  classical
  intro x
  let S := baseCechSystem (baseAction (pnBase R N) (resolutionTerm R N F j)) (pnSys R N)
  let T := baseCechSystem (baseAction (pnBase R N) (resolutionKernel R N F j)) (pnSys R N)
  have hlift : ∀ I : {I : Finset (Fin (N + 1)) // I.card = q + 1},
      ∃ y : S.M I.1, (resolutionπ R N F j).app (stdInter R N I.1) y = x.1 I.1 := by
    intro I
    apply s3bPresentation_sections_surjective R N F j
    apply Finset.card_pos.mp
    rw [I.2]
    omega
  choose y hy using hlift
  let c := (concentratedCochainsEquiv S (q + 1)).symm y
  refine ⟨c, ?_⟩
  apply (concentratedCochainsEquiv T (q + 1)).injective
  funext I
  change (resolutionπ R N F j).app (stdInter R N I.1) (c.1 I.1) = x.1 I.1
  have hc : c.1 I.1 = y I :=
    congrFun ((concentratedCochainsEquiv S (q + 1)).apply_symm_apply y) I
  rw [hc]
  exact hy I

/-- The next actual differential fills the kernel of the presentation on cochains. -/
theorem s3bPresentation_cochains_exact (j q : ℕ)
    (x : actualModuleCochains (resolutionTerm R N F j) q)
    (hx : moduleCechLinearMap (resolutionπ R N F j) q x = 0) :
    ∃ y : actualModuleCochains (resolutionTerm R N F (j + 1)) q,
      moduleCechLinearMap (s3bTwistDifferential R N F j) q y = x := by
  classical
  let S := baseCechSystem (baseAction (pnBase R N) (resolutionTerm R N F (j + 1))) (pnSys R N)
  let T := baseCechSystem (baseAction (pnBase R N) (resolutionTerm R N F j)) (pnSys R N)
  have hlift : ∀ I : {I : Finset (Fin (N + 1)) // I.card = q + 1},
      ∃ y : S.M I.1, (s3bTwistDifferential R N F j).app (stdInter R N I.1) y = x.1 I.1 := by
    intro I
    apply s3bPresentation_sections_exact R N F j
    · apply Finset.card_pos.mp
      rw [I.2]
      omega
    · exact congrFun (congrArg Subtype.val hx) I.1
  choose y hy using hlift
  let c := (concentratedCochainsEquiv S (q + 1)).symm y
  refine ⟨c, ?_⟩
  apply (concentratedCochainsEquiv T (q + 1)).injective
  funext I
  change (s3bTwistDifferential R N F j).app (stdInter R N I.1) (c.1 I.1) = x.1 I.1
  have hc : c.1 I.1 = y I :=
    congrFun ((concentratedCochainsEquiv S (q + 1)).apply_symm_apply y) I
  rw [hc]
  exact hy I

/-- Exactness at each positive resolution column, in every Čech degree. -/
theorem s3bDifferential_cochains_exact (j q : ℕ)
    (x : actualModuleCochains (resolutionTerm R N F (j + 1)) q)
    (hx : moduleCechLinearMap (s3bTwistDifferential R N F j) q x = 0) :
    ∃ y : actualModuleCochains (resolutionTerm R N F (j + 2)) q,
      moduleCechLinearMap (s3bTwistDifferential R N F (j + 1)) q y = x := by
  classical
  let S := baseCechSystem (baseAction (pnBase R N) (resolutionTerm R N F (j + 2))) (pnSys R N)
  let T := baseCechSystem (baseAction (pnBase R N) (resolutionTerm R N F (j + 1))) (pnSys R N)
  have hlift : ∀ I : {I : Finset (Fin (N + 1)) // I.card = q + 1},
      ∃ y : S.M I.1, (s3bTwistDifferential R N F (j + 1)).app (stdInter R N I.1) y = x.1 I.1 := by
    intro I
    apply s3bDifferential_sections_exact R N F j
    · apply Finset.card_pos.mp
      rw [I.2]
      omega
    · exact congrFun (congrArg Subtype.val hx) I.1
  choose y hy using hlift
  let c := (concentratedCochainsEquiv S (q + 1)).symm y
  refine ⟨c, ?_⟩
  apply (concentratedCochainsEquiv T (q + 1)).injective
  funext I
  change (s3bTwistDifferential R N F (j + 1)).app (stdInter R N I.1) (c.1 I.1) = x.1 I.1
  have hc : c.1 I.1 = y I :=
    congrFun ((concentratedCochainsEquiv S (q + 1)).apply_symm_apply y) I
  rw [hc]
  exact hy I

end ArithCoh.PNSerre
