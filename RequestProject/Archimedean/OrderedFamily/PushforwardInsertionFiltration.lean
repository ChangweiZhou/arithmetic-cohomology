module

public import RequestProject.Archimedean.OrderedFamily.AffineSupportedQuotient
public import RequestProject.DRR.Divisor.DoubleInsertionCokernel
public import RequestProject.ProjectiveFiniteness.ModuleSections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-!
# The actual pushforward filtration for one further section insertion

The maps are the original categorical cokernel maps. The right map is locally
surjective because the first supported quotient has zero H¹ over each affine
parameter open. The original section identity identifies the left pushforward
with the actual pulled-back line, including when sections coincide.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.ClosedImmersion ArithCoh.Curves ArithCoh.ProjectiveFiniteness
  ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.DRR.Divisor

variable {X B : Scheme.{0}} (π : X ⟶ B) (s : B ⟶ X)
  [IsClosedImmersion s] (hs : s ≫ π = 𝟙 B)
  [hExtX : HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  [hExtB : HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology B) AddCommGrpCat.{0})]
  [hInjB : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology B) AddCommGrpCat.{0})]
  {N M : X.Modules} (hN : LocallyRankOne N) (j : N ⟶ M) [Mono j]

/-- The original cokernel filtration, pushed to the actual parameter scheme. -/
abbrev pushforwardInsertionFiltration : ShortComplex B.Modules :=
  (cokernelFiltration (insertionSequence s N).f j).map (Scheme.Modules.pushforward π)

include hExtB hInjB hN hs in
/-- Surjectivity of the literal quotient map over every affine base open. -/
theorem pushforwardInsertionFiltration_g_surjective
    (U : B.Opens) (hU : IsAffineOpen U) :
    Function.Surjective ((pushforwardInsertionFiltration π s j).g.app U) := by
  let S := cokernelFiltration (insertionSequence s N).f j
  have hS : S.ShortExact := cokernelFiltration_shortExact _ _
  let F : X.Modules ⥤ CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
    SheafOfModules.toSheaf.{0} X.ringCatSheaf
  haveI := modulesToAb_preservesFiniteColimits X
  haveI : PreservesFiniteLimits F := by
    change PreservesFiniteLimits (SheafOfModules.toSheaf.{0} X.ringCatSheaf)
    infer_instance
  have hA : (S.map F).ShortExact := hS.map_of_exact F
  haveI : Subsingleton ((S.map F).X₁.H' 1 (π ⁻¹ᵁ U)) :=
    insertionCokernel_H1_subsingleton_over_affine s N hN π hs U hU
  intro q
  have hq : q ∈ (connectingSections hA (π ⁻¹ᵁ U)).ker := by
    rw [AddMonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  rw [connectingSections_ker] at hq
  exact hq

include hExtB hInjB hN hs in
/-- The actual pushforward filtration is short exact. Only the supported
line obstruction is used; the ambient sheaves need no vanishing hypothesis. -/
theorem pushforwardInsertionFiltration_shortExact :
    (pushforwardInsertionFiltration π s j).ShortExact := by
  let S := cokernelFiltration (insertionSequence s N).f j
  have hS : S.ShortExact := cokernelFiltration_shortExact _ _
  haveI := hS.mono_f
  apply shortExact_of_sections
  · intro U
    exact app_injective_of_mono S.f (π ⁻¹ᵁ U)
  · intro U b hb
    exact exists_app_eq_of_shortExact hS (π ⁻¹ᵁ U) b hb
  · intro U t x hx
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    obtain ⟨v, hv⟩ := pushforwardInsertionFiltration_g_surjective π s hs hN j V hV
      (((pushforwardInsertionFiltration π s j).X₃).presheaf.map
        (homOfLE hVU).op t)
    exact ⟨V, hVU, hxV, v, hv⟩

/-- The left term is the genuine restriction line on the parameter scheme.
Every comparison is a canonical pushforward or cokernel comparison. -/
def pushforwardInsertionFiltration_leftIso :
    (pushforwardInsertionFiltration π s j).X₁ ≅ (Scheme.Modules.pullback s).obj N :=
  (Scheme.Modules.pushforward π).mapIso (insertionSupportedQuotientIso s N hN) ≪≫
    (Scheme.Modules.pushforwardComp s π).app ((Scheme.Modules.pullback s).obj N) ≪≫
    (Scheme.Modules.pushforwardCongr hs).app ((Scheme.Modules.pullback s).obj N) ≪≫
    (Scheme.Modules.pushforwardId B).app ((Scheme.Modules.pullback s).obj N)

include hN hs in
/-- Local rank one of the left term is derived from the original line. -/
theorem pushforwardInsertionFiltration_left_locallyRankOne :
    LocallyRankOne (pushforwardInsertionFiltration π s j).X₁ :=
  locallyRankOne_of_iso (pushforwardInsertionFiltration_leftIso π s hs hN j)
    (pullback_locallyRankOne s N hN)

end ArithCoh.DRR.Divisor
