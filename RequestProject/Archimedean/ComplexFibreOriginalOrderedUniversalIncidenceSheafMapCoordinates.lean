import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceSheafMap
import RequestProject.RelativeCanonical.IdealSections
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Characterize the genuine global incidence sheaf map by actual section restriction

The new map of sheaf modules
  I(j≫i) → i_* I(j)
was constructed globally from the true structure maps and
kernel-preserving direct image. For eventual sheafification
of the affine I1/(I1I2) isomorphisms, it is crucial to
identify the actual component of this map on ALL opens.

This file proves as an equality of MORPHISMS of genuine
O_T-module sheaves that the composite

   I(j≫i) → i_* I(j) → i_* O_D

equals

   I(j≫i) → O_T → i_* O_D.

Thus on every open U, the image in O_D(i^-1 U) of the
incidence restriction of x is literally the original
scheme ring restriction of its image in O_T(U).
This uniquely characterizes the actual global morphism
and ensures it is NOT an arbitrary gluing of affine
coordinate identifications.

Specialize the relation to BOTH true tautological
sections j1,j2 of the actual ordered universal double
D=V(I1I2), whose compositions into T are s1,s2.

NEXT: prove this globally defined morphism is epi using
the actual surjective affine ideal-image theorem, and its
kernel is the true product ideal sheaf I1I2. That gives
the supported sheaf quotient and finite-flat rank two.

Source-only, no Lean/Lake/CI, no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-- The CATEGORICAL original composite ideal restriction
is characterized by the actual ambient restriction map,
at every open of the original target T.

This is the missing global map-level comparison, not a
formal equality of chosen basis coordinates. -/
theorem originalCompositeIdealToIncidencePushforward_comp_inclusion
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T) :
    originalCompositeIdealToIncidencePushforward j i ≫
      (Scheme.Modules.pushforward i).map (immersionIdealInclusion j) =
    immersionIdealInclusion (j ≫ i) ≫ structureSheafMap i := by
  let F := Scheme.Modules.pushforward i
  let ψ := structureSheafMap j
  let h := (Scheme.Modules.pushforwardComp j i).app
    (SheafOfModules.unit B.ringCatSheaf)
  let w : immersionIdealSheaf (j ≫ i) ⟶
      F.obj (SheafOfModules.unit D.ringCatSheaf) :=
    immersionIdealInclusion (j ≫ i) ≫ structureSheafMap i
  have hw : w ≫ F.map ψ = 0 := by
    have hz : w ≫ F.map ψ ≫ h.hom = 0 := by
      dsimp only [w, immersionIdealInclusion]
      rw [← Category.assoc, ← originalStructureSheafMap_comp j i]
      exact kernel.condition (structureSheafMap (j ≫ i))
    apply (cancel_mono h.hom).mp
    exact hz
  change (kernel.lift (F.map ψ) w hw ≫
      (PreservesKernel.iso F ψ).inv) ≫
        F.map (kernel.ι ψ) = w
  rw [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- ACTUAL original first ideal-to-incidence map:
following it with the genuine inclusion into i_*O_D
equals restricting the original ideal section via
the original closed immersion i:D→T. -/
theorem complexFibreOriginalOrderedFirstIdealToIncidence_comp_inclusion :
    complexFibreOriginalOrderedFirstIdealToIncidence C σ ≫
      (Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleImmersion C σ)).map
          (immersionIdealInclusion
            (complexFibreOriginalOrderedDoubleFirstSection C σ)) =
    immersionIdealInclusion
      (complexFibreOriginalOrderedDoubleSectionFirst C σ) ≫
    structureSheafMap (complexFibreOriginalOrderedDoubleImmersion C σ) := by
  let j := complexFibreOriginalOrderedDoubleFirstSection C σ
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  have hfac : j ≫ i =
      complexFibreOriginalOrderedDoubleSectionFirst C σ :=
    complexFibreOriginalOrderedDoubleFirstSection_fac C σ
  rw [← hfac]
  exact originalCompositeIdealToIncidencePushforward_comp_inclusion j i

/-- Symmetric genuine quotient comparison for the SECOND
incidence and ORIGINAL second tautological ideal on T,
including nonreduced diagonal points. -/
theorem complexFibreOriginalOrderedSecondIdealToIncidence_comp_inclusion :
    complexFibreOriginalOrderedSecondIdealToIncidence C σ ≫
      (Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleImmersion C σ)).map
          (immersionIdealInclusion
            (complexFibreOriginalOrderedDoubleSecondSection C σ)) =
    immersionIdealInclusion
      (complexFibreOriginalOrderedDoubleSectionSecond C σ) ≫
    structureSheafMap (complexFibreOriginalOrderedDoubleImmersion C σ) := by
  let j := complexFibreOriginalOrderedDoubleSecondSection C σ
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  have hfac : j ≫ i =
      complexFibreOriginalOrderedDoubleSectionSecond C σ :=
    complexFibreOriginalOrderedDoubleSecondSection_fac C σ
  rw [← hfac]
  exact originalCompositeIdealToIncidencePushforward_comp_inclusion j i

/-- The global original morphism's **open-section formula**:
its first incidence sheaf component, included into the
actual double structure sheaf, equals the true ring
restriction of the original ideal section for every
open U⊂T, with no affine/open-triviality assumption. -/
theorem complexFibreOriginalOrderedFirstIdealToIncidence_app
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).Opens)
    (x : Γ(immersionIdealSheaf
      (complexFibreOriginalOrderedDoubleSectionFirst C σ), U)) :
    ((Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleImmersion C σ)).map
      (immersionIdealInclusion
        (complexFibreOriginalOrderedDoubleFirstSection C σ))).app U
      ((complexFibreOriginalOrderedFirstIdealToIncidence C σ).app U x) =
    ((complexFibreOriginalOrderedDoubleImmersion C σ).app U).hom
      ((immersionIdealInclusion
        (complexFibreOriginalOrderedDoubleSectionFirst C σ)).app U x) := by
  have h := Scheme.Modules.Hom.comp_app
    (complexFibreOriginalOrderedFirstIdealToIncidence C σ)
    ((Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleImmersion C σ)).map
        (immersionIdealInclusion
          (complexFibreOriginalOrderedDoubleFirstSection C σ))) U
  exact congrArg (fun f => f x)
    (congrArg (fun f => f.app U)
      (complexFibreOriginalOrderedFirstIdealToIncidence_comp_inclusion C σ))

end ArithCoh.Archimedean
