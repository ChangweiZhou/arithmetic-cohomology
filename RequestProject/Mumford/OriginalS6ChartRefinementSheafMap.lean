module

public import RequestProject.Mumford.OriginalS6ChartRefinementMultiplication
public import RequestProject.TwistGeneration.ChartMapGluing

/-!
# G1.9: actual chart-refinement SHEAF morphism, not only global sections

The H7 original Cartier outer squares were proved on actual
global chart sections, using literal cocycle restrictions.
However original `pullbackChartIso E.ι` and the canonical
original `lineFrameIso` live at the SHEAF level. A comparison
only on global sections does not authorize transporting those
maps through `Scheme.Modules.pullback`.

This module constructs the missing true sheaf-level refinement
homomorphism, for genuine compatible chart sections on EVERY
open W, directly by restriction of the structural ring sheaf:

  (rho_W(s))_j = res_{W∩V_j}^{W∩U_(tau j)}(s_(tau j)).

The cocycle identity `ChartCocycleRefines` ensures this
defines a section of the genuine refined chart sheaf. We
prove the actual `Gamma(X,W)`-linearity, sheaf restriction
naturality, and identify the component on W=top with the
original H7 `chartRefinementSections` map.

No generic norm-line map, Picard relation, auxiliary determinant
or comparison scalar is a theorem parameter.

The resulting `chartRefinementSheafHom` is an ACTUAL morphism
`chartModule U g ⟶ chartModule V g'`. Consequently the
original Cartier pullback functor can act on it. The
remaining G1.9 geometric square is now precise: prove the
native `pullbackChartIso` intertwines this actual
sheaf-level refinement with the componentwise E-chart
restriction. Only then identify it with the canonical
intrinsic original atlas arrow and transfer the two
H7 B-linear multiplication squares to genuine B_v-positive
norm naturality.

Uncompiled source candidate; no Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {X : Scheme.{0}} {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι) (hτ : ∀ j, V j ≤ U (τ j))
  (g : ChartCocycle U) (g' : ChartCocycle V)
  (h : ChartCocycleRefines U V τ hτ g g')

/-- Actual refinement restriction on EVERY open W, not merely
on the global section module. The source and target are the
native compatible-subtuple module sheaves. -/
noncomputable def chartRefinementAt (W : X.Opens) :
    ChartSec U g W →ₗ[Γ(X, W)] ChartSec V g' W where
  toFun s :=
    ⟨fun j => resO (inf_le_inf le_rfl (hτ j)) (s.1 (τ j)), by
      intro j k
      have hc := congrArg
        (resO (inf_le_inf le_rfl
          (inf_le_inf (hτ j) (hτ k))))
        (s.compat (τ j) (τ k))
      simp only [map_mul, resO_resO] at hc
      simpa only [h j k, resO_resO] using hc⟩
  map_add' s t := by
    apply ChartSec.ext'
    intro j
    change resO (inf_le_inf le_rfl (hτ j))
      (s.1 (τ j) + t.1 (τ j)) =
      resO (inf_le_inf le_rfl (hτ j)) (s.1 (τ j)) +
      resO (inf_le_inf le_rfl (hτ j)) (t.1 (τ j))
    exact map_add _ _ _
  map_smul' r s := by
    apply ChartSec.ext'
    intro j
    change resO (inf_le_inf le_rfl (hτ j))
      (resO inf_le_left r * s.1 (τ j)) =
      resO inf_le_left r *
      resO (inf_le_inf le_rfl (hτ j)) (s.1 (τ j))
    rw [map_mul, resO_resO]

/-- The exact componentwise actual structural restriction,
on a general open W. -/
@[simp] theorem chartRefinementAt_apply (W : X.Opens)
    (s : ChartSec U g W) (j : κ) :
    (chartRefinementAt U V τ hτ g g' h W s).1 j =
      resO (inf_le_inf le_rfl (hτ j)) (s.1 (τ j)) :=
  rfl

/-- Genuine sheaf naturality, not just a commutative square
on global sections: refining and then restricting W→W'
is precisely the same original section as restricting first
and then refining the smaller open. -/
theorem chartRefinementAt_res {W W' : X.Opens}
    (hW : W' ≤ W) (s : ChartSec U g W) :
    chartRes hW (chartRefinementAt U V τ hτ g g' h W s) =
      chartRefinementAt U V τ hτ g g' h W'
        (chartRes hW s) := by
  apply ChartSec.ext'
  intro j
  change
    resO (inf_le_inf hW le_rfl)
      (resO (inf_le_inf le_rfl (hτ j)) (s.1 (τ j))) =
    resO (inf_le_inf le_rfl (hτ j))
      (resO (inf_le_inf hW le_rfl) (s.1 (τ j)))
  simp only [resO_resO]

/-- The source-to-refined map is an actual morphism of the
ORIGINAL chart MODULE SHEAVES. This is the object required
to compare with Mathlib's `Scheme.Modules.pullback`. -/
noncomputable def chartRefinementSheafHom :
    chartModule U g ⟶ chartModule V g' :=
  ⟨{ app := fun W =>
        ModuleCat.ofHom (chartRefinementAt U V τ hτ g g' h W.unop)
     naturality := fun {W W'} f => by
       ext s
       exact (chartRefinementAt_res U V τ hτ g g' h f.unop.le s).symm }⟩

/-- The sheaf morphism's genuine component at W is exactly
the constructed chart-section refinement linear map. -/
@[simp] theorem chartRefinementSheafHom_app (W : X.Opens)
    (s : ChartSec U g W) :
    (chartRefinementSheafHom U V τ hτ g g' h).app W s =
      chartRefinementAt U V τ hτ g g' h W s :=
  rfl

/-- At W=top, the sheaf map reduces literally to the
ALREADY CONSTRUCTED original H7 refinement map. No
alternative choice of global atlas-change arrow occurs. -/
theorem chartRefinementSheafHom_global :
    (chartRefinementSheafHom U V τ hτ g g' h).app ⊤ =
      (chartRefinementSections U V τ hτ g g' h).toLinearMap := by
  apply LinearMap.ext
  intro s
  apply ChartSec.ext'
  intro j
  rfl

end ArithCoh.Mumford.OriginalS6Divisor
