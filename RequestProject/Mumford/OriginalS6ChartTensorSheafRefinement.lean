module

public import RequestProject.Mumford.OriginalS6ChartTensorPresheafRefinement
public import RequestProject.RelativeCanonical.SheafTensor
public import RequestProject.RelativeCanonical.ChartTensor

/-!
# G1.9: REAL sheafTensor / chartTensorIso NATURALITY under chart refinement

The previous file proved the key genuine presheaf square
  (rho₁ tensor rho₂) ; chartTensorPresheafMap(V)
       = chartTensorPresheafMap(U) ; rho₃
on EVERY original open using the actual structure-sheaf
restriction maps and the native Mathlib tensorHom on
pure tensor sections. This module transports that
equation through the ACTUAL module-sheafification functor,
not through an asserted comparison of determinant classes.

First, the existing original `sheafifyUnderlyingIso` is the
COUNIT of the genuine module sheafification adjunction.
Its naturality is derived directly from the adjunction's
native `counit.naturality`, rather than a new compatibility
extra postulate.

Then apply the true sheafification functor to the proved
presheaf square and use that counit naturality to prove the
ACTUAL chart tensor diagram

  sheafTensor(Chart_U(g1),Chart_U(g2))
     -- sheafTensorMap(rho1,rho2) -->
  sheafTensor(Chart_V(g1'),Chart_V(g2'))
          |                             |
        chartTensorIso(U)           chartTensorIso(V)
          |                             |
          v                             v
      Chart_U(g3) ----rho3----> Chart_V(g3').

This proves the missing general G1.9 sheaf-tensor
naturality: the tensor object is the original SHEAFIFIED
tensor product, not the merely sectionwise tensor presheaf.
No new norm line, Mumford section, or comparison scalar is
introduced or supplied as a theorem hypothesis.

The next specialized step is to apply this exact geometric
square to the SAME ORIGINAL omega frame twice, with the
real two-atlas a-left and b-right refinement and the actual
omega² product cocycle, then transport it through original
lineFrameIso and Cartier pullbackChartIso to identify the
squared outer canonical atlas changes.

SOURCE CANDIDATE ONLY. No Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section NativeSheafificationCounit

variable {X : Scheme.{0}}

/-- The ACTUAL counit defining `sheafifyUnderlyingIso`
is natural with respect to every genuine morphism
of module sheaves. This is the native adjunction
naturality, not a separately chosen comparison. -/
theorem sheafifyUnderlyingIso_natural
    {M N : X.Modules} (u : M ⟶ N) :
    (PresheafOfModules.sheafification
        (𝟙 X.ringCatSheaf.val)).map u.val ≫
      (sheafifyUnderlyingIso N).hom =
    (sheafifyUnderlyingIso M).hom ≫ u := by
  have hn := (PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).counit.naturality u
  simpa only [sheafifyUnderlyingIso,
    CategoryTheory.Functor.comp_map, asIso_hom] using hn

end NativeSheafificationCounit

section GenuineChartTensorNaturality

variable {X : Scheme.{0}} {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι) (hτ : ∀ j, V j ≤ U (τ j))

variable (g₁ g₂ g₃ : ChartCocycle U)
  (g₁' g₂' g₃' : ChartCocycle V)
  (h₁ : ChartCocycleRefines U V τ hτ g₁ g₁')
  (h₂ : ChartCocycleRefines U V τ hτ g₂ g₂')
  (h₃ : ChartCocycleRefines U V τ hτ g₃ g₃')
  (hm : ∀ i j, g₃.transition i j =
    g₁.transition i j * g₂.transition i j)
  (hm' : ∀ i j, g₃'.transition i j =
    g₁'.transition i j * g₂'.transition i j)
  (hU : (⨆ i, U i) = ⊤) (hV : (⨆ j, V j) = ⊤)

/-- **The original sheaf tensor refinement square**.
This equation is a map of the ACTUAL sheafified tensor line
sheaves. Its source is the genuine
`sheafTensor` of two original chart sheaves, not an
artificial tensor of H0 lines.

Proof: apply the module-sheafification functor to the
actual presheaf square, then cancel the original
sheafification COUNIT by its native naturality.
There are no arbitrary bundle or norm isomorphisms. -/
theorem chartTensorIso_refinement_natural :
    sheafTensorMap
        (chartRefinementSheafHom U V τ hτ g₁ g₁' h₁)
        (chartRefinementSheafHom U V τ hτ g₂ g₂' h₂) ≫
      (chartTensorIso hm' hV).hom =
    (chartTensorIso hm hU).hom ≫
      chartRefinementSheafHom U V τ hτ g₃ g₃' h₃ := by
  let Sh := PresheafOfModules.sheafification
    (𝟙 X.ringCatSheaf.val)
  let r₁ := chartRefinementSheafHom U V τ hτ g₁ g₁' h₁
  let r₂ := chartRefinementSheafHom U V τ hτ g₂ g₂' h₂
  let r₃ := chartRefinementSheafHom U V τ hτ g₃ g₃' h₃
  let tU := chartTensorPresheafMap hm
  let tV := chartTensorPresheafMap hm'
  have hP :
      PresheafOfModules.Monoidal.tensorHom r₁.val r₂.val ≫ tV =
      tU ≫ r₃.val :=
    chartTensorPresheafMap_refinement
      U V τ hτ g₁ g₂ g₃ g₁' g₂' g₃'
      h₁ h₂ h₃ hm hm'
  have hS := congrArg Sh.map hP
  have hC := sheafifyUnderlyingIso_natural r₃
  change (Sh.map (PresheafOfModules.Monoidal.tensorHom r₁.val r₂.val)) ≫
    (Sh.map tV ≫
      (sheafifyUnderlyingIso (chartModule V g₃')).hom) =
    (Sh.map tU ≫
      (sheafifyUnderlyingIso (chartModule U g₃)).hom) ≫ r₃
  rw [← Category.assoc, ← Sh.map_comp, hP,
      Sh.map_comp, Category.assoc, hC]
  simp only [Category.assoc]

end GenuineChartTensorNaturality

end ArithCoh.Mumford.OriginalS6Divisor
