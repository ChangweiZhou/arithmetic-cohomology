module

public import RequestProject.ProjectiveTwists.PNTwistMultiplication

/-!
# G1.9: true change-of-cover restriction preserves chart multiplication

The ORIGINAL omega and omega² divisor charts are actual sheaves of
compatible local sections. For different affine covers the missing
OUTER multiplication naturality cannot be inferred from an equality
of determinant ideals or an abstract atlas-change equivalence.

This file constructs the genuinely geometric restriction between
chart SECTION modules for a concrete refinement V_j ≤ U_(τ j).
Its hypotheses are the exact restrictions of the ORIGINAL cocycle
transition elements, not any determinant or norm comparison.

The construction sends the j-th section component to the actual
structure-sheaf restriction of the τ(j)-th component. We prove:
  * the resulting tuple satisfies the REAL chart cocycle equation;
  * the map is Γ(X,⊤)-linear, on the whole compatible-section module;
  * chart-section multiplication COMMUTES with this restriction as
    an equality of actual section elements, for all s and t.

This is the algebraic mechanism for BOTH OUTER maps a → mixed(a,b)
and swapped(mixed(a,b)) → b. To instantiate it for the ORIGINAL
Cartier E one must identify the transition functions of the
restricted omega and omega² frames with literal cocycle restrictions
using lineTransition_res and pullbackCocycle, then identify these
restriction maps with the native intrinsic sheaf atlas arrows.
That specific geometric identification remains the frontier.

Nothing here assumes an intrinsic Mumford section, abstract norm map,
or equality of Picard classes. Originally an uncompiled source candidate;
repaired (public inclusion lemmas, reserved `λ` binder renamed) and checked
on 2026-10-14.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom

namespace ArithCoh.Mumford.OriginalS6Divisor

section ActualChartCoverRestriction

variable {X : Scheme.{0}} {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι)
  (hτ : ∀ j, V j ≤ U (τ j))

include hτ in
/-- The genuine inclusion of the j-th REFINED chart section open
into its old τ(j) chart section open. -/
theorem chartRefine_section_le (j : κ) :
    ⊤ ⊓ V j ≤ ⊤ ⊓ U (τ j) :=
  inf_le_inf le_rfl (hτ j)

include hτ in
/-- The corresponding inclusion on the two-chart overlap,
before evaluating the ORIGINAL cocycle equation. -/
theorem chartRefine_overlap_le (j k : κ) :
    ⊤ ⊓ (V j ⊓ V k) ≤ ⊤ ⊓ (U (τ j) ⊓ U (τ k)) :=
  inf_le_inf le_rfl (inf_le_inf (hτ j) (hτ k))

/-- A checkable, explicitly geometric condition: the transition
on each refined overlap is the literal restriction of the
original transition to that original intersection. This does
NOT supply or mention an arbitrary line-map or determinant scalar. -/
def ChartCocycleRefines (g : ChartCocycle U) (g' : ChartCocycle V) : Prop :=
  ∀ j k, g'.transition j k =
    resO (inf_le_inf (hτ j) (hτ k)) (g.transition (τ j) (τ k))

/-- Construct the real global-section restriction map of original
compatible chart tuples, on every refined chart, using only the
underlying sheaf restrictions and the actual cocycle identity. -/
noncomputable def chartRefinementSections
    (g : ChartCocycle U) (g' : ChartCocycle V)
    (h : ChartCocycleRefines U V τ hτ g g') :
    ChartSec U g ⊤ →ₗ[Γ(X, ⊤)] ChartSec V g' ⊤ where
  toFun s :=
    ⟨fun j => resO (chartRefine_section_le U V τ hτ j) (s.1 (τ j)), by
      intro j k
      have hc := congrArg
        (resO (chartRefine_overlap_le U V τ hτ j k))
        (s.compat (τ j) (τ k))
      -- Both sides are now restrictions to the SAME genuine
      -- triple intersection, with no supplementary choice.
      simp only [map_mul, resO_resO] at hc
      simpa only [h j k, resO_resO] using hc⟩
  map_add' s t := by
    apply ChartSec.ext'
    intro j
    change resO (chartRefine_section_le U V τ hτ j)
        (s.1 (τ j) + t.1 (τ j)) =
      resO (chartRefine_section_le U V τ hτ j) (s.1 (τ j)) +
        resO (chartRefine_section_le U V τ hτ j) (t.1 (τ j))
    exact map_add _ _ _
  map_smul' r s := by
    apply ChartSec.ext'
    intro j
    change resO (chartRefine_section_le U V τ hτ j)
        (resO inf_le_left r * s.1 (τ j)) =
      resO inf_le_left r *
        resO (chartRefine_section_le U V τ hτ j) (s.1 (τ j))
    rw [map_mul, resO_resO]

/-- The original chart-section restriction really acts by
componentwise restriction. This fixes every coefficient on every
refined chart without a generic determinant frame. -/
@[simp] theorem chartRefinementSections_apply
    (g : ChartCocycle U) (g' : ChartCocycle V)
    (h : ChartCocycleRefines U V τ hτ g g')
    (s : ChartSec U g ⊤) (j : κ) :
    (chartRefinementSections U V τ hτ g g' h s).1 j =
      resO (chartRefine_section_le U V τ hτ j) (s.1 (τ j)) :=
  rfl

/-- **The missing outer-square algebraic core.**
Refining a genuine pair of ORIGINAL chart sections and then
multiplying is exactly the same section as multiplying on the
old cover and restricting the product. The source and target
sections are actual ChartSec submodules of compatible tuples.

The cocycle hypotheses are ONLY the literal transition
restriction equations, and the product-cocycle equations are
the true original sectionwise multiplication compatibility.
No norm-line arrow or scalar is postulated. -/
theorem chartRefinementSections_mul
    (g₁ g₂ g₃ : ChartCocycle U)
    (g₁' g₂' g₃' : ChartCocycle V)
    (h₁ : ChartCocycleRefines U V τ hτ g₁ g₁')
    (h₂ : ChartCocycleRefines U V τ hτ g₂ g₂')
    (h₃ : ChartCocycleRefines U V τ hτ g₃ g₃')
    (hm : ∀ i j, g₃.transition i j =
      g₁.transition i j * g₂.transition i j)
    (hm' : ∀ j k, g₃'.transition j k =
      g₁'.transition j k * g₂'.transition j k)
    (s : ChartSec U g₁ ⊤) (t : ChartSec U g₂ ⊤) :
    chartRefinementSections U V τ hτ g₃ g₃' h₃
        (chartSecMul hm s t) =
      chartSecMul hm'
        (chartRefinementSections U V τ hτ g₁ g₁' h₁ s)
        (chartRefinementSections U V τ hτ g₂ g₂' h₂ t) := by
  apply ChartSec.ext'
  intro j
  change resO (chartRefine_section_le U V τ hτ j)
      (s.1 (τ j) * t.1 (τ j)) =
    resO (chartRefine_section_le U V τ hτ j) (s.1 (τ j)) *
      resO (chartRefine_section_le U V τ hτ j) (t.1 (τ j))
  exact map_mul _ _ _

end ActualChartCoverRestriction


section ActualRefinementCoherence

variable {X : Scheme.{0}} {ι κ μ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (W : μ → X.Opens)
  (τ : κ → ι) (σ : μ → κ)
  (hτ : ∀ j, V j ≤ U (τ j))
  (hσ : ∀ k, W k ≤ V (σ k))

/-- The TRUE transition equation remains the literal restriction
of the ORIGINAL one through two successive affine refinements.
This is actual composition of structure-sheaf restrictions,
not equality of two norm lines. -/
theorem chartCocycleRefines_comp
    (g : ChartCocycle U) (h : ChartCocycle V)
    (k : ChartCocycle W)
    (hg : ChartCocycleRefines U V τ hτ g h)
    (hh : ChartCocycleRefines V W σ hσ h k) :
    ChartCocycleRefines U W (τ ∘ σ)
      (fun j => (hσ j).trans (hτ (σ j))) g k := by
  intro j j'
  rw [hh j j', hg (σ j) (σ j'), resO_resO]
  rfl

/-- **Three-cover coherence on ACTUAL compatible chart sections**:
restricting U→V→W gives LITERALLY the same section map as
restricting directly U→W.

Together with `chartRefinementSections_mul` this proves that
actual chart multiplication is functorial through iterated
refinements (including triple-overlap refinements), before
passing to determinant or norm lines. -/
theorem chartRefinementSections_comp
    (g : ChartCocycle U) (h : ChartCocycle V)
    (k : ChartCocycle W)
    (hg : ChartCocycleRefines U V τ hτ g h)
    (hh : ChartCocycleRefines V W σ hσ h k) :
    (chartRefinementSections V W σ hσ h k hh).comp
      (chartRefinementSections U V τ hτ g h hg) =
    chartRefinementSections U W (τ ∘ σ)
      (fun j => (hσ j).trans (hτ (σ j))) g k
      (chartCocycleRefines_comp U V W τ σ hτ hσ g h k hg hh) := by
  apply LinearMap.ext
  intro s
  apply ChartSec.ext'
  intro j
  change resO (inf_le_inf le_rfl (hσ j))
      (resO (inf_le_inf le_rfl (hτ (σ j)))
        (s.1 (τ (σ j)))) =
      resO (inf_le_inf le_rfl ((hσ j).trans (hτ (σ j))))
        (s.1 (τ (σ j)))
  rw [resO_resO]

end ActualRefinementCoherence

end ArithCoh.Mumford.OriginalS6Divisor
