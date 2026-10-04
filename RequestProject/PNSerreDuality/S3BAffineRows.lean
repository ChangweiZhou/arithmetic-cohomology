module

public import RequestProject.PNSerreDuality.S3BTwoTermCech
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherent
public import RequestProject.Projective.QcohAffineVanishing

/-!
# Exact section rows of the actual S3B resolution

On each nonempty standard affine intersection, the genuine presentation maps are surjective
on sections. Their kernels are the images of the actual S3B differentials. This is the
horizontal exactness input for the finite Čech-degree filtration of the augmentation.
No flatness or projectivity of the resolved sheaf is assumed.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.TwistGeneration
  ArithCoh.ProjectiveFiniteness

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- The actual S3B presentation is onto on every nonempty standard intersection. -/
theorem s3bPresentation_sections_surjective (j : ℕ) {I : Finset (Fin (N + 1))}
    (hI : I.Nonempty) :
    Function.Surjective ((resolutionπ R N F j).app (stdInter R N I)) := by
  haveI : (kernel (resolutionπ R N F j)).IsFinitePresentation := by
    rw [← resolutionKernel_succ R N F j]
    infer_instance
  let U := stdInter R N I
  have hU : IsAffineOpen U := isAffineOpen_stdInter (R := R) hI
  exact sections_g_surjective_of_cechRefinable
    (abelianKernelSequence_shortExact (resolutionπ R N F j)) U
    (cechRefinable_of_localizesOn hU
      (localizesOn_of_isQuasicoherent (kernel (resolutionπ R N F j)) hU))

/-- The next actual S3B differential fills the sectionwise kernel of the presentation. -/
theorem s3bPresentation_sections_exact (j : ℕ) {I : Finset (Fin (N + 1))}
    (hI : I.Nonempty) (x : Γ(resolutionTerm R N F j, stdInter R N I))
    (hx : (resolutionπ R N F j).app (stdInter R N I) x = 0) :
    ∃ y : Γ(resolutionTerm R N F (j + 1), stdInter R N I),
      (s3bTwistDifferential R N F j).app (stdInter R N I) y = x := by
  let U := stdInter R N I
  obtain ⟨z, hz⟩ := sections_exact
    (abelianKernelSequence_shortExact (resolutionπ R N F j)) U x hx
  let e := eqToIso (resolutionKernel_succ R N F j)
  obtain ⟨y, hy⟩ := s3bPresentation_sections_surjective R N F (j + 1) hI (e.inv.app U z)
  refine ⟨y, ?_⟩
  change (kernel.ι (resolutionπ R N F j)).app U
    (e.hom.app U ((resolutionπ R N F (j + 1)).app U y)) = x
  rw [hy]
  have he := congrArg (fun g => g.app U z) e.inv_hom_id
  change e.hom.app U (e.inv.app U z) = z at he
  rw [he]
  exact hz

/-- Consecutive actual S3B section maps are exact in every positive resolution degree. -/
theorem s3bDifferential_sections_exact (j : ℕ) {I : Finset (Fin (N + 1))}
    (hI : I.Nonempty) (x : Γ(resolutionTerm R N F (j + 1), stdInter R N I))
    (hx : (s3bTwistDifferential R N F j).app (stdInter R N I) x = 0) :
    ∃ y : Γ(resolutionTerm R N F (j + 2), stdInter R N I),
      (s3bTwistDifferential R N F (j + 1)).app (stdInter R N I) y = x := by
  apply s3bPresentation_sections_exact R N F (j + 1) hI x
  let U := stdInter R N I
  let e := eqToIso (resolutionKernel_succ R N F j)
  have hinj := sections_f_injective
    (abelianKernelSequence_shortExact (resolutionπ R N F j)) U
  have he0 : e.hom.app U ((resolutionπ R N F (j + 1)).app U x) = 0 := by
    apply hinj
    change (s3bTwistDifferential R N F j).app U x =
      (kernel.ι (resolutionπ R N F j)).app U 0
    simpa using hx
  have he := congrArg (fun g => g.app U ((resolutionπ R N F (j + 1)).app U x)) e.hom_inv_id
  change e.inv.app U (e.hom.app U ((resolutionπ R N F (j + 1)).app U x)) =
    (resolutionπ R N F (j + 1)).app U x at he
  rw [he0, map_zero] at he
  exact he.symm

end ArithCoh.PNSerre
