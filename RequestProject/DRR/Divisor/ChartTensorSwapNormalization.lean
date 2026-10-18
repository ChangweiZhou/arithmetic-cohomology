module

public import RequestProject.DRR.Divisor.CanonicalTensorSymmetry
public import RequestProject.SerreLambda.SheafTensorFrameCoordinates

/-!
# Genuine chart multiplication identifies the frame swap with tensor symmetry

The original DRR horizontal-line commutor is constructed through TWO
`chartTensorIso` maps, in opposite factor order. The symmetric
sheafification braiding was constructed independently in
`CanonicalTensorSymmetry`.

Here the source of any possible line-unit discrepancy is removed
*at its original chart-level multiplication*, before any determinant
or geometric RR statement. Componentwise original chart
multiplication obeys x_i*y_i = y_i*x_i on every original open, hence
the opposite-order chartTensorIso maps agree after applying the
actual canonical tensor swap, as morphisms of original module sheaves.

No free basis for a global invertible module, CUBE hypothesis,
unit scalar, analytic normalization or H¹ vanishing is assumed.
The results are uncompiled source candidates; no Lean build was run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
  (g h : ChartCocycle U)

/-- The two original chart multiplications commute on ALL actual
chart-compatible section tuples, not only on chosen coordinate bases. -/
theorem chartTensorProductSections_comm
    {W : X.Opens} (x : ChartSec U g W) (y : ChartSec U h W) :
    chartSecMul (g'' := productChartCocycle g h)
        (fun _ _ => rfl) x y =
      chartSecMul (g := h) (g' := g)
        (g'' := productChartCocycle g h)
        (fun _ _ => mul_comm _ _) y x := by
  apply ChartSec.ext'
  intro i
  simp only [chartSecMul_apply]
  exact mul_comm _ _

/-- The ORIGINAL frame-chart commutor: multiply the chart tensors into
the common product chart line, then undo the multiplication in the
opposite order. This is the exact middle pair of maps in
`HorizontalIteration.tensorCommLineIso` with its common frames. -/
def originalChartSwapIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor (chartModule U g) (chartModule U h) ≅
      sheafTensor (chartModule U h) (chartModule U g) :=
  (chartTensorIso (g'' := productChartCocycle g h)
      (fun _ _ => rfl) hU) ≪≫
    (chartTensorIso (g := h) (g' := g)
      (g'' := productChartCocycle g h)
      (fun _ _ => mul_comm _ _) hU).symm

/-- The frame-chart commutor IS the canonical symmetric tensor map
on the same original sheafTensor objects, not merely an isomorphism
between their Picard classes. The proof applies the original opposite
chartTensorIso (an isomorphism) and uses the original
`chartTensorIso_section` for each direction. -/
theorem originalChartSwapIso_eq_canonical (hU : (⨆ i, U i) = ⊤) :
    (originalChartSwapIso g h hU).hom =
      (canonicalSheafTensorSwap
        (chartModule U g) (chartModule U h)).hom := by
  apply sheafTensorSection_hom_ext
  intro W x y
  let fwd := chartTensorIso (g'' := productChartCocycle g h)
    (fun _ _ => rfl) hU
  let rev := chartTensorIso (g := h) (g' := g)
    (g'' := productChartCocycle g h)
    (fun _ _ => mul_comm _ _) hU
  apply (ConcreteCategory.bijective_of_isIso (rev.hom.app W)).1
  calc
    rev.hom.app W
        ((originalChartSwapIso g h hU).hom.app W
          (sheafTensorSection
            (chartModule U g) (chartModule U h) W
              (x ⊗ₜ[Γ(X, W)] y))) =
      fwd.hom.app W
        (sheafTensorSection
          (chartModule U g) (chartModule U h) W
            (x ⊗ₜ[Γ(X, W)] y)) := by
          change rev.hom.app W
              (rev.inv.app W
                (fwd.hom.app W
                  (sheafTensorSection
                    (chartModule U g) (chartModule U h) W
                      (x ⊗ₜ[Γ(X, W)] y)))) = _
          rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
            rev.inv_hom_id]
          rfl
    _ = chartSecMul (g'' := productChartCocycle g h)
          (fun _ _ => rfl) x y :=
      chartTensorIso_section (g := g) (g' := h)
        (g'' := productChartCocycle g h) (fun _ _ => rfl) hU W x y
    _ = chartSecMul (g := h) (g' := g)
          (g'' := productChartCocycle g h)
          (fun _ _ => mul_comm _ _) y x :=
      chartTensorProductSections_comm g h x y
    _ = rev.hom.app W
          (sheafTensorSection
            (chartModule U h) (chartModule U g) W
              (y ⊗ₜ[Γ(X, W)] x)) :=
      (chartTensorIso_section (g := h) (g' := g)
        (g'' := productChartCocycle g h)
        (fun _ _ => mul_comm _ _) hU W y x).symm
    _ = rev.hom.app W
          ((canonicalSheafTensorSwap
            (chartModule U g) (chartModule U h)).hom.app W
            (sheafTensorSection
              (chartModule U g) (chartModule U h) W
                (x ⊗ₜ[Γ(X, W)] y))) := by
          rw [canonicalSheafTensorSwap_tmul]

end ArithCoh.DRR.Divisor
