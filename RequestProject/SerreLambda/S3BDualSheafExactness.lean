module

public import RequestProject.SerreLambda.S3BDualSheafLocalHomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.Sheaves.LocallySurjective

/-! The actual S3B dual sheaf complex is exact away from the codimension.
The passage from local calculations to sheaf exactness uses the actual kernel
lift and local surjectivity on an ambient basis. It makes no assertion that
sections over an arbitrary open preserve exact sequences. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

section BasisExactness

variable {Y : Scheme.{0}}

local instance (V : Y.Opens) :
    (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Surjectivity on an actual topological basis makes a module-sheaf morphism
epi, by local lifting in its underlying abelian sheaf. -/
theorem moduleSheaf_epi_of_surjective_on_basis
    {B : Set Y.Opens} (hB : Opens.IsBasis B) {F G : SheafOfModules.{0} Y.ringCatSheaf} (f : F ⟶ G)
    (hf : ∀ V ∈ B, Function.Surjective
      ((SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).map f)) : Epi f := by
  haveI : CategoryTheory.Sheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf Y.ringCatSheaf).map f) := by
    apply (TopCat.Presheaf.isLocallySurjective_iff _).2
    intro U t x hx
    obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.mp hB) hx
    obtain ⟨s, hs⟩ := hf V hV (G.val.presheaf.map (homOfLE hVU).op t)
    exact ⟨V, homOfLE hVU, ⟨s, hs⟩, hxV⟩
  haveI : Epi ((SheafOfModules.toSheaf Y.ringCatSheaf).map f) :=
    CategoryTheory.Sheaf.epi_of_isLocallySurjective _
  exact (SheafOfModules.toSheaf Y.ringCatSheaf).epi_of_epi_map inferInstance

/-- Evaluated exactness lifts sections of the actual sheaf kernel. The
evaluated kernel inclusion is monic because evaluation preserves limits. -/
theorem moduleSheaf_kernelLift_surjective_of_evaluation_exact
    (S : ShortComplex (SheafOfModules.{0} Y.ringCatSheaf)) (V : Y.Opens)
    (hS : (S.map (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V))).Exact) :
    Function.Surjective
      ((SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).map
        (kernel.lift S.g S.f S.zero)) := by
  let E := SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)
  haveI : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  haveI : PreservesFiniteLimits E := by
    dsimp only [E]
    infer_instance
  intro t
  have hz : E.map S.g (E.map (kernel.ι S.g) t) = 0 := by
    rw [← ModuleCat.comp_apply, ← E.map_comp, kernel.condition, E.map_zero]
    rfl
  obtain ⟨s, hs⟩ := (ShortComplex.moduleCat_exact_iff (S.map E)).mp hS
    (E.map (kernel.ι S.g) t) hz
  refine ⟨s, ?_⟩
  apply (ModuleCat.mono_iff_injective (E.map (kernel.ι S.g))).mp inferInstance
  rw [← ModuleCat.comp_apply, ← E.map_comp, kernel.lift_ι]
  exact hs

/-- Exactness of all evaluated short complexes on a basis implies actual
sheaf exactness, through the locally surjective actual kernel lift. -/
theorem moduleSheaf_exact_of_evaluation_exact_on_basis
    {B : Set Y.Opens} (hB : Opens.IsBasis B) (S : ShortComplex (SheafOfModules.{0} Y.ringCatSheaf))
    (hS : ∀ V ∈ B,
      (S.map (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V))).Exact) :
    S.Exact := by
  apply S.exact_iff_epi_kernel_lift.mpr
  exact moduleSheaf_epi_of_surjective_on_basis hB (kernel.lift S.g S.f S.zero)
    (fun V hV => moduleSheaf_kernelLift_surjective_of_evaluation_exact S V (hS V hV))

end BasisExactness

variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R] {X : Scheme.{0}}
    (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
    [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
    {c : ℕ} (A : RegularImmersionAtlas i c)

include A

/-- The original all-column dual sheaf complex is exact in every degree
other than the regular-immersion codimension, including degree zero. -/
theorem s3bDualSheafComplex_exactAt_of_ne_codimension (hL : LocallyRankOne L)
    (q : ℕ) (hq : q ≠ c) :
    (s3bDualSheafComplex R N ((Scheme.Modules.pushforward i).obj L)).ExactAt q := by
  apply moduleSheaf_exact_of_evaluation_exact_on_basis
    (s3bDualAdmissibleAffine_isBasis i L A hL)
  intro V hV
  change (s3bDualSheafSectionComplex R N ((Scheme.Modules.pushforward i).obj L) V).ExactAt q
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact subsingleton_of_forall_eq 0
    (s3bDualSheafSectionHomology_eq_zero_of_ne_codimension i L A V hV q hq)

/-- Consequently, the actual sheaf homology vanishes outside codimension c. -/
theorem s3bDualSheafHomology_isZero_of_ne_codimension (hL : LocallyRankOne L)
    (q : ℕ) (hq : q ≠ c) :
    IsZero ((s3bDualSheafComplex R N ((Scheme.Modules.pushforward i).obj L)).homology q) :=
  (s3bDualSheafComplex_exactAt_of_ne_codimension i L A hL q hq).isZero_homology

end ArithCoh.SerreLambda
