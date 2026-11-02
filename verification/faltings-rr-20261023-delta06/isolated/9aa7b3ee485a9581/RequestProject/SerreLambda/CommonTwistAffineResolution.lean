module

public import RequestProject.SerreLambda.CommonTwistResolution
public import RequestProject.PNSerreDuality.S3BAffineProjectiveResolution

/-! The tailored common strict twist resolution on each original affine
chart. Exactness and projectivity follow from its constructed epi/kernel
rows and its actual finite-twist coordinates. This retains all columns for
the global augmentation comparison; only later trace calculations use a
finite degree window. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.PNSerre
open ArithCoh.ProjectiveFiniteness ArithCoh.SheafCoh

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (V : (space R N).Opens) (hV : IsAffineOpen V)

include hV in
/-- Every common presentation is onto on actual affine sections. -/
theorem commonTwistPresentation_sections_surjective (n : ℕ) :
    Function.Surjective ((commonTwistStage R N F G f n).π.app V) := by
  haveI : (kernel (commonTwistStage R N F G f n).π).IsFinitePresentation :=
    (commonTwistStage R N F G f n).next.finitePresentation
  exact sections_g_surjective_of_cechRefinable
    (abelianKernelSequence_shortExact (commonTwistStage R N F G f n).π) V
    (cechRefinable_of_localizesOn hV
      (localizesOn_of_isQuasicoherent (kernel (commonTwistStage R N F G f n).π) hV))

include hV in
/-- The next common differential fills the actual presentation kernel. -/
theorem commonTwistPresentation_sections_exact (n : ℕ)
    (x : Γ(commonTwistTerm R N F G f n, V))
    (hx : (commonTwistStage R N F G f n).π.app V x = 0) :
    ∃ y : Γ(commonTwistTerm R N F G f (n + 1), V),
      (commonTwistDifferential R N F G f n).app V y = x := by
  obtain ⟨z, hz⟩ := sections_exact
    (abelianKernelSequence_shortExact (commonTwistStage R N F G f n).π) V x hx
  obtain ⟨y, hy⟩ := commonTwistPresentation_sections_surjective R N F G f V hV (n + 1) z
  refine ⟨y, ?_⟩
  change (kernel.ι (commonTwistStage R N F G f n).π).app V
    ((commonTwistStage R N F G f (n + 1)).π.app V y) = x
  rw [hy]
  exact hz

include hV in
/-- Every positive common affine section row is exact. -/
theorem commonTwistDifferential_sections_exact (n : ℕ)
    (x : Γ(commonTwistTerm R N F G f (n + 1), V))
    (hx : (commonTwistDifferential R N F G f n).app V x = 0) :
    ∃ y : Γ(commonTwistTerm R N F G f (n + 2), V),
      (commonTwistDifferential R N F G f (n + 1)).app V y = x := by
  apply commonTwistPresentation_sections_exact R N F G f V hV (n + 1) x
  have hi := sections_f_injective
    (abelianKernelSequence_shortExact (commonTwistStage R N F G f n).π) V
  apply hi
  change (commonTwistDifferential R N F G f n).app V x =
    (kernel.ι (commonTwistStage R N F G f n).π).app V 0
  simpa only [map_zero] using hx

/-- The all-column complex of sections of the actual common twist terms. -/
def commonTwistSectionComplex : ChainComplex (ModuleCat Γ(space R N, V)) ℕ :=
  ChainComplex.of
    (fun n => ModuleCat.of Γ(space R N, V) Γ(commonTwistTerm R N F G f n, V))
    (fun n => s3bAffineSectionMap V (commonTwistDifferential R N F G f n))
    (fun n => by
      rw [← s3bAffineSectionMap_comp, commonTwistDifferential_comp, s3bAffineSectionMap_zero])

@[simp] theorem commonTwistSectionComplex_d (n : ℕ) :
    (commonTwistSectionComplex R N F G f V).d (n + 1) n =
      s3bAffineSectionMap V (commonTwistDifferential R N F G f n) :=
  ChainComplex.of_d _ _ _ n

@[simp] theorem commonTwistSectionComplex_d_apply (n : ℕ)
    (x : Γ(commonTwistTerm R N F G f (n + 1), V)) :
    (commonTwistSectionComplex R N F G f V).d (n + 1) n x =
      (commonTwistDifferential R N F G f n).app V x := by
  rw [commonTwistSectionComplex_d]
  rfl

include hV in
theorem commonTwistSectionComplex_exactAt_succ (n : ℕ) :
    (commonTwistSectionComplex R N F G f V).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ x, (commonTwistSectionComplex R N F G f V).d (n + 1) n x = 0 →
    ∃ y, (commonTwistSectionComplex R N F G f V).d (n + 1 + 1) (n + 1) y = x
  simpa only [commonTwistSectionComplex_d_apply] using
    commonTwistDifferential_sections_exact R N F G f V hV n

/-- The original common augmentation, with the original source section map. -/
def commonTwistSectionAugmentation :
    commonTwistSectionComplex R N F G f V ⟶
      (ChainComplex.single₀ (ModuleCat Γ(space R N, V))).obj
        (ModuleCat.of Γ(space R N, V) Γ(F, V)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨s3bAffineSectionMap V (commonTwistAugmentation R N F G f), by
      rw [commonTwistSectionComplex_d, ← s3bAffineSectionMap_comp]
      have hz : commonTwistDifferential R N F G f 0 ≫
          commonTwistAugmentation R N F G f = 0 := by
        simp only [commonTwistDifferential, commonTwistAugmentation, Category.assoc,
          kernel.condition, CategoryTheory.Limits.comp_zero]
      rw [hz, s3bAffineSectionMap_zero]⟩

@[simp] theorem commonTwistSectionAugmentation_f_zero :
    (commonTwistSectionAugmentation R N F G f V).f 0 =
      s3bAffineSectionMap V (commonTwistAugmentation R N F G f) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

include hV in
/-- Genuine affine quasi-isomorphism of the all-column augmentation. -/
theorem commonTwistSectionAugmentation_quasiIso :
    QuasiIso (commonTwistSectionAugmentation R N F G f V) := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · constructor
      · rw [ShortComplex.moduleCat_exact_iff]
        change ∀ x, (commonTwistSectionAugmentation R N F G f V).f 0 x = 0 →
          ∃ y, (commonTwistSectionComplex R N F G f V).d 1 0 y = x
        simpa only [commonTwistSectionAugmentation_f_zero, s3bAffineSectionMap_apply,
          commonTwistSectionComplex_d_apply, commonTwistAugmentation] using
          commonTwistPresentation_sections_exact R N F G f V hV 0
      · change Epi ((commonTwistSectionAugmentation R N F G f V).f 0)
        rw [commonTwistSectionAugmentation_f_zero, ModuleCat.epi_iff_surjective]
        exact commonTwistPresentation_sections_surjective R N F G f V hV 0
    · exact (commonTwistSectionComplex R N F G f V).shape _ _ (by simp)
    · rfl
    · rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact commonTwistSectionComplex_exactAt_succ R N F G f V hV n
    · apply ChainComplex.exactAt_succ_single_obj

/-- Actual finite-free chart coordinates make every common section term
projective; the module being resolved is not assumed projective. -/
theorem commonTwistSectionTerm_projective (a : Fin (N + 1))
    (ha : V ≤ stdOpen R N a) (n : ℕ) :
    Projective (ModuleCat.of Γ(space R N, V) Γ(commonTwistTerm R N F G f n, V)) := by
  let P := (commonTwistStage R N F G f n).presentation
  let e := twistSumSectionEquiv (fun _ : Fin P.rank => -(P.degree : ℤ)) V a ha
  exact ModuleCat.projective_of_free ((Pi.basisFun Γ(space R N, V) (Fin P.rank)).map e.symm)

/-- The constructed common resolution is an actual projective resolution
on each original affine standard-chart subopen. -/
def commonTwistSectionResolution (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) :
    ProjectiveResolution (ModuleCat.of Γ(space R N, V) Γ(F, V)) where
  complex := commonTwistSectionComplex R N F G f V
  projective n := commonTwistSectionTerm_projective R N F G f V a ha n
  π := commonTwistSectionAugmentation R N F G f V
  quasiIso := commonTwistSectionAugmentation_quasiIso R N F G f V hV

end ArithCoh.SerreLambda
