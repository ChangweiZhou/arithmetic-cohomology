module

public import RequestProject.Archimedean.ComplexFibreHolomorphicLineSheaf
public import RequestProject.Archimedean.ComplexFibreOpenLineLocalDolbeault
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The actual line Dolbeault short exact sequence of sheaves

The local lifting theorem supplies local surjectivity of the actual dbar
morphism. Its kernel is the independently defined analytic coefficient sheaf.
This is sheaf exactness; global surjectivity or cohomology vanishing is not
asserted, since global sections need not preserve this epimorphism.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineDolbeaultSheafExactPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The standard abelian structure across the actual topological-sheaf wrapper. -/
instance complexFibreLineSheafAbelian :
    Abelian (TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ))) := by
  unfold TopCat.Sheaf
  infer_instance

/-- The constructed local lifts establish the actual site's local-surjectivity
condition, rather than imposing it as an input. -/
theorem complexFibreLineDbarPresheafHom_isLocallySurjective
    (hL : LocallyRankOne L) :
    TopCat.Presheaf.IsLocallySurjective
      (complexFibreLineDbarPresheafHom C σ hSmooth L) := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro Ω α p hp
  obtain ⟨V, hVΩ, hpV, β, hβ⟩ :=
    complexFibreOpenLineDbar_locally_surjective C σ hSmooth L hL Ω p hp α
  exact ⟨V, homOfLE hVΩ, ⟨β, hβ⟩, hpV⟩

/-- Actual local surjectivity makes dbar an epimorphism of sheaves.
It does not make its map on global sections surjective. -/
theorem complexFibreLineDbarSheafHom_epi (hL : LocallyRankOne L) :
    Epi (complexFibreLineDbarSheafHom C σ hSmooth L) := by
  letI : CategoryTheory.Sheaf.IsLocallySurjective
      (complexFibreLineDbarSheafHom C σ hSmooth L) :=
    complexFibreLineDbarPresheafHom_isLocallySurjective C σ hSmooth L hL
  exact CategoryTheory.Sheaf.epi_of_isLocallySurjective
    (complexFibreLineDbarSheafHom C σ hSmooth L)

/-- The intrinsic holomorphic line sheaf followed by the actual smooth
degree-zero and degree-one sheaves, with their already constructed maps. -/
def complexFibreLineDolbeaultSheafShortComplex :
    ShortComplex (TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ))) :=
  ShortComplex.mk (complexFibreHolomorphicLineSheafInclusion C σ hSmooth L)
    (complexFibreLineDbarSheafHom C σ hSmooth L)
    (complexFibreHolomorphicLineSheafInclusion_comp_dbar C σ hSmooth L)

/-- The genuine analytic line Dolbeault sequence is short exact as sheaves. -/
theorem complexFibreLineDolbeaultSheaf_shortExact (hL : LocallyRankOne L) :
    (complexFibreLineDolbeaultSheafShortComplex C σ hSmooth L).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (complexFibreLineDolbeaultSheafShortComplex C σ hSmooth L).exact_of_f_is_kernel
      (complexFibreHolomorphicLineSheaf_isKernel C σ hSmooth L)
  · change Mono (complexFibreHolomorphicLineSheafInclusion C σ hSmooth L)
    infer_instance
  · change Epi (complexFibreLineDbarSheafHom C σ hSmooth L)
    exact complexFibreLineDbarSheafHom_epi C σ hSmooth L hL

end ArithCoh.Archimedean
