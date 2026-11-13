module

public import RequestProject.PNSerreDuality.S3BAffineRows
public import RequestProject.PNSerreDuality.S3BAffineSectionCoordinates
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# The actual S3B resolution on an affine chart

Sections on an affine open contained in a standard chart turn every actual finite twist sum
into a finite free module. The actual S3B differentials and augmentation therefore form a
projective resolution over the coordinate ring of that open. Every resolution column is kept;
no projectivity or flatness of the resolved sheaf is required.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.TwistGeneration
  ArithCoh.ProjectiveFiniteness

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- Every actual S3B presentation is onto on sections over an arbitrary affine open. -/
theorem s3bPresentation_affine_sections_surjective (V : (space R N).Opens)
    (hV : IsAffineOpen V) (m : ℕ) :
    Function.Surjective ((resolutionπ R N F m).app V) := by
  haveI : (kernel (resolutionπ R N F m)).IsFinitePresentation := by
    rw [← resolutionKernel_succ R N F m]
    infer_instance
  exact sections_g_surjective_of_cechRefinable
    (abelianKernelSequence_shortExact (resolutionπ R N F m)) V
    (cechRefinable_of_localizesOn hV
      (localizesOn_of_isQuasicoherent (kernel (resolutionπ R N F m)) hV))

/-- The next actual differential fills the kernel of the actual presentation. -/
theorem s3bPresentation_affine_sections_exact (V : (space R N).Opens)
    (hV : IsAffineOpen V) (m : ℕ) (x : Γ(resolutionTerm R N F m, V))
    (hx : (resolutionπ R N F m).app V x = 0) :
    ∃ y : Γ(resolutionTerm R N F (m + 1), V),
      (s3bTwistDifferential R N F m).app V y = x := by
  obtain ⟨z, hz⟩ := sections_exact
    (abelianKernelSequence_shortExact (resolutionπ R N F m)) V x hx
  let e := eqToIso (resolutionKernel_succ R N F m)
  obtain ⟨y, hy⟩ := s3bPresentation_affine_sections_surjective R N F V hV (m + 1)
    (e.inv.app V z)
  refine ⟨y, ?_⟩
  change (kernel.ι (resolutionπ R N F m)).app V
    (e.hom.app V ((resolutionπ R N F (m + 1)).app V y)) = x
  rw [hy]
  have he := congrArg (fun g => g.app V z) e.inv_hom_id
  change e.hom.app V (e.inv.app V z) = z at he
  rw [he]
  exact hz

/-- Consecutive actual S3B section differentials are exact in every positive degree. -/
theorem s3bDifferential_affine_sections_exact (V : (space R N).Opens)
    (hV : IsAffineOpen V) (m : ℕ) (x : Γ(resolutionTerm R N F (m + 1), V))
    (hx : (s3bTwistDifferential R N F m).app V x = 0) :
    ∃ y : Γ(resolutionTerm R N F (m + 2), V),
      (s3bTwistDifferential R N F (m + 1)).app V y = x := by
  apply s3bPresentation_affine_sections_exact R N F V hV (m + 1) x
  let e := eqToIso (resolutionKernel_succ R N F m)
  have hinj := sections_f_injective
    (abelianKernelSequence_shortExact (resolutionπ R N F m)) V
  have he0 : e.hom.app V ((resolutionπ R N F (m + 1)).app V x) = 0 := by
    apply hinj
    change (s3bTwistDifferential R N F m).app V x =
      (kernel.ι (resolutionπ R N F m)).app V 0
    simpa using hx
  have he := congrArg (fun g => g.app V ((resolutionπ R N F (m + 1)).app V x)) e.hom_inv_id
  change e.inv.app V (e.hom.app V ((resolutionπ R N F (m + 1)).app V x)) =
    (resolutionπ R N F (m + 1)).app V x at he
  rw [he0, map_zero] at he
  exact he.symm

/-- The literal all-column S3B chain complex of sections over `V`. -/
def s3bAffineSectionComplex (V : (space R N).Opens) :
    ChainComplex (ModuleCat Γ(space R N, V)) ℕ :=
  ChainComplex.of
    (fun m => ModuleCat.of Γ(space R N, V) Γ(resolutionTerm R N F m, V))
    (fun m => s3bAffineSectionMap V (s3bTwistDifferential R N F m)) (fun m => by
      rw [← s3bAffineSectionMap_comp]
      have h : s3bTwistDifferential R N F (m + 1) ≫ s3bTwistDifferential R N F m = 0 := by
        conv_lhs => rw [show s3bTwistDifferential R N F m = resolutionπ R N F (m + 1) ≫
          eqToHom (resolutionKernel_succ R N F m) ≫ kernel.ι (resolutionπ R N F m) from rfl]
        rw [← Category.assoc, s3bTwistDifferential_comp_presentation, zero_comp]
      rw [h, s3bAffineSectionMap_zero])

@[simp] theorem s3bAffineSectionComplex_X (V : (space R N).Opens) (m : ℕ) :
    (s3bAffineSectionComplex R N F V).X m =
      ModuleCat.of Γ(space R N, V) Γ(resolutionTerm R N F m, V) := rfl

@[simp] theorem s3bAffineSectionComplex_d (V : (space R N).Opens) (m : ℕ) :
    (s3bAffineSectionComplex R N F V).d (m + 1) m =
      s3bAffineSectionMap V (s3bTwistDifferential R N F m) :=
  ChainComplex.of_d _ _ _ m

@[simp] theorem s3bAffineSectionComplex_d_apply (V : (space R N).Opens) (m : ℕ)
    (x : Γ(resolutionTerm R N F (m + 1), V)) :
    (s3bAffineSectionComplex R N F V).d (m + 1) m x =
      (s3bTwistDifferential R N F m).app V x := by
  rw [s3bAffineSectionComplex_d]
  rfl

theorem s3bAffineSectionComplex_exactAt_succ (V : (space R N).Opens)
    (hV : IsAffineOpen V) (m : ℕ) :
    (s3bAffineSectionComplex R N F V).ExactAt (m + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (m + 1 + 1) (m + 1) m (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ x, (s3bAffineSectionComplex R N F V).d (m + 1) m x = 0 →
    ∃ y, (s3bAffineSectionComplex R N F V).d (m + 1 + 1) (m + 1) y = x
  simpa only [s3bAffineSectionComplex_d_apply] using
    s3bDifferential_affine_sections_exact R N F V hV m

/-- The actual zero-degree presentation, as the augmentation of the section complex. -/
def s3bAffineSectionAugmentation (V : (space R N).Opens) :
    s3bAffineSectionComplex R N F V ⟶
      (ChainComplex.single₀ (ModuleCat Γ(space R N, V))).obj
        (ModuleCat.of Γ(space R N, V) Γ(F, V)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨s3bAffineSectionMap V (resolutionπ R N F 0), by
      rw [s3bAffineSectionComplex_d, ← s3bAffineSectionMap_comp,
        s3bTwistDifferential_comp_presentation, s3bAffineSectionMap_zero]⟩

@[simp] theorem s3bAffineSectionAugmentation_f_zero (V : (space R N).Opens) :
    (s3bAffineSectionAugmentation R N F V).f 0 =
      s3bAffineSectionMap V (resolutionπ R N F 0) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

theorem s3bAffineSectionAugmentation_quasiIso (V : (space R N).Opens)
    (hV : IsAffineOpen V) : QuasiIso (s3bAffineSectionAugmentation R N F V) := by
  refine ⟨fun m => ?_⟩
  cases m with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · constructor
      · rw [ShortComplex.moduleCat_exact_iff]
        change ∀ x, (s3bAffineSectionAugmentation R N F V).f 0 x = 0 →
          ∃ y, (s3bAffineSectionComplex R N F V).d 1 0 y = x
        simpa only [s3bAffineSectionAugmentation_f_zero, s3bAffineSectionMap_apply,
          s3bAffineSectionComplex_d_apply] using
          s3bPresentation_affine_sections_exact R N F V hV 0
      · change Epi ((s3bAffineSectionAugmentation R N F V).f 0)
        rw [s3bAffineSectionAugmentation_f_zero, ModuleCat.epi_iff_surjective]
        exact s3bPresentation_affine_sections_surjective R N F V hV 0
    · exact (s3bAffineSectionComplex R N F V).shape _ _ (by simp)
    · rfl
    · rfl
  | succ m =>
    rw [quasiIsoAt_iff_exactAt']
    · exact s3bAffineSectionComplex_exactAt_succ R N F V hV m
    · apply ChainComplex.exactAt_succ_single_obj

/-- The all-column actual affine section resolution, over the affine coordinate ring. -/
def s3bAffineSectionResolution (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) :
    ProjectiveResolution (ModuleCat.of Γ(space R N, V) Γ(F, V)) where
  complex := s3bAffineSectionComplex R N F V
  projective m := s3bAffineSectionTerm_projective R N F V a ha m
  π := s3bAffineSectionAugmentation R N F V
  quasiIso := s3bAffineSectionAugmentation_quasiIso R N F V hV

@[simp] theorem s3bAffineSectionResolution_complex (V : (space R N).Opens)
    (hV : IsAffineOpen V) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) :
    (s3bAffineSectionResolution R N F V hV a ha).complex =
      s3bAffineSectionComplex R N F V := rfl

@[simp] theorem s3bAffineSectionResolution_π_f_zero (V : (space R N).Opens)
    (hV : IsAffineOpen V) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) :
    (s3bAffineSectionResolution R N F V hV a ha).π.f 0 =
      s3bAffineSectionMap V (resolutionπ R N F 0) :=
  s3bAffineSectionAugmentation_f_zero R N F V

@[simp] theorem s3bAffineSectionResolution_d_apply (V : (space R N).Opens)
    (hV : IsAffineOpen V) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
    (m : ℕ) (x : Γ(resolutionTerm R N F (m + 1), V)) :
    (s3bAffineSectionResolution R N F V hV a ha).complex.d (m + 1) m x =
      (s3bTwistDifferential R N F m).app V x :=
  s3bAffineSectionComplex_d_apply R N F V m x

@[simp] theorem s3bAffineSectionResolution_π_f_zero_apply (V : (space R N).Opens)
    (hV : IsAffineOpen V) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
    (x : Γ(resolutionTerm R N F 0, V)) :
    (s3bAffineSectionResolution R N F V hV a ha).π.f 0 x =
      (resolutionπ R N F 0).app V x := by
  rw [s3bAffineSectionResolution_π_f_zero]
  rfl

end ArithCoh.PNSerre
