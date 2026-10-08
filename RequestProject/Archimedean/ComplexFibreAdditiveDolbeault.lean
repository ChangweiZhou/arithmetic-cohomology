module

public import RequestProject.Archimedean.ComplexFibreLineDolbeaultSheafExact
public import RequestProject.SheafCohomology.H1CokerAcyclic
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# The actual Dolbeault sequence as additive sheaves

Forgetting complex scalar multiplication retains the actual coefficient
carriers and restrictions. The kernel and local lifting maps therefore give
the corresponding genuine short exact sequence of additive sheaves, the
category used by the existing derived sheaf-cohomology implementation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance additiveDolbeaultPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Ordinary scalar forgetting on the actual analytic site. -/
def complexFibreLineForgetAdditive :
    TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ)) ⥤
      Sheaf (Opens.grothendieckTopology (ComplexRationalPoint C σ)) AddCommGrpCat :=
  sheafCompose _ (forget₂ (ModuleCat ℂ) AddCommGrpCat)

instance complexFibreLineForgetAdditive_additive :
    (complexFibreLineForgetAdditive C σ).Additive where
  map_add := rfl

instance complexFibreLineForgetAdditive_preservesZeroMorphisms :
    (complexFibreLineForgetAdditive C σ).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance complexFibreLineForgetAdditive_preservesLimits :
    PreservesLimits (complexFibreLineForgetAdditive C σ) := by
  let F := complexFibreLineForgetAdditive C σ
  let G := sheafToPresheaf (Opens.grothendieckTopology (ComplexRationalPoint C σ))
    AddCommGrpCat
  haveI : PreservesLimits (F ⋙ G) := by
    change PreservesLimits
      (sheafToPresheaf _ (ModuleCat ℂ) ⋙
        (Functor.whiskeringRight _ (ModuleCat ℂ) AddCommGrpCat).obj
          (forget₂ (ModuleCat ℂ) AddCommGrpCat))
    infer_instance
  exact preservesLimits_of_reflects_of_preserves F G

/-- The actual coefficient sequence with only its complex scalar action forgotten. -/
def complexFibreAdditiveDolbeaultShortComplex :
    ShortComplex
      (Sheaf (Opens.grothendieckTopology (ComplexRationalPoint C σ)) AddCommGrpCat) :=
  (complexFibreLineDolbeaultSheafShortComplex C σ hSmooth L).map
    (complexFibreLineForgetAdditive C σ)

/-- The unchanged smooth degree-zero coefficients as an additive sheaf. -/
abbrev complexFibreSmoothLineZeroAdditiveSheaf :=
  (complexFibreAdditiveDolbeaultShortComplex C σ hSmooth L).X₂

/-- The unchanged smooth degree-one coefficients as an additive sheaf. -/
abbrev complexFibreSmoothLineOneAdditiveSheaf :=
  (complexFibreAdditiveDolbeaultShortComplex C σ hSmooth L).X₃

/-- The actual intrinsic holomorphic coefficient sheaf with scalars forgotten. -/
abbrev complexFibreHolomorphicLineAdditiveSheaf :=
  (complexFibreAdditiveDolbeaultShortComplex C σ hSmooth L).X₁

/-- The additive differential is locally surjective by the same constructed
local primitive, with the same values and restriction maps. -/
theorem complexFibreAdditiveDolbeault_g_locallySurjective (hL : LocallyRankOne L) :
    Sheaf.IsLocallySurjective (complexFibreAdditiveDolbeaultShortComplex C σ hSmooth L).g := by
  change TopCat.Presheaf.IsLocallySurjective
    (X := TopCat.of (ComplexRationalPoint C σ))
    (complexFibreAdditiveDolbeaultShortComplex C σ hSmooth L).g.val
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro Ω α p hp
  obtain ⟨V, hVΩ, hpV, β, hβ⟩ :=
    complexFibreOpenLineDbar_locally_surjective C σ hSmooth L hL Ω p hp α
  exact ⟨V, homOfLE hVΩ, ⟨β, hβ⟩, hpV⟩

/-- The genuine line Dolbeault sequence remains short exact after scalar forgetting. -/
theorem complexFibreAdditiveDolbeault_shortExact (hL : LocallyRankOne L) :
    (complexFibreAdditiveDolbeaultShortComplex C σ hSmooth L).ShortExact := by
  have hS := complexFibreLineDolbeaultSheaf_shortExact C σ hSmooth L hL
  haveI := hS.mono_f
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact hS.exact.map_of_mono_of_preservesKernel
      (complexFibreLineForgetAdditive C σ) hS.mono_f inferInstance
  · change Mono ((complexFibreLineForgetAdditive C σ).map
      (complexFibreLineDolbeaultSheafShortComplex C σ hSmooth L).f)
    infer_instance
  · letI := complexFibreAdditiveDolbeault_g_locallySurjective C σ hSmooth L hL
    exact Sheaf.epi_of_isLocallySurjective _

end ArithCoh.Archimedean
