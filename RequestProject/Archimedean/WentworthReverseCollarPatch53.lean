module

public import RequestProject.Archimedean.WentworthReverseAnalyticFamily49

set_option autoImplicit false

/-!
# W08 (5.3): global finite-basis domination from a core/collar cover

The full canonical-mass DCT requires a bound on both blocks of
differential coefficients over R_t, not just inside the neck.

A compact core away from the nodal point admits a standard uniform
bound via fixed-domain holomorphic convergence. The moving collar is
controlled by the *actual* two expansion shapes (4.10)/(4.11), with
common bounds proved from continuity of their analytic coefficients
on a single fixed compact polydisk.

This theorem assembles these two estimates into ONE eventual bound U
for all normalized abelian differentials on the retained component.
It requires explicit chart identifications and eventual core/collar
coverage; it does not assert those geometric properties by definition.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- The combined uniform coefficient bound required by
canonical_mass_from_complex_period_degeneration.

The plus-indexed normalized abelian differentials use W_plus on the
plus collar, whereas the minus-indexed differentials, vanishing on
the plus component in the limit, use W_minus after exchanging the
two plumbing components in Lemma 4.9. -/
theorem canonical_basis_uniform_from_core_and_analytic_collar
    {X : Type*} (F : Filter ℂ)
    (gp gm : ℕ) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (S : ℂ → Set X) (core : Set X) (collar : ℂ → Set X)
    (chart : ℂ → X → ℂ)
    (u : ℂ → X → Fin gp → ℂ)
    (v : ℂ → X → Fin gm → ℂ)
    (fp gpFun : ℂ × ℂ → Fin gp → ℂ)
    (hp : ℂ → Fin gp → ℂ)
    (fm gmFun : ℂ × ℂ → Fin gm → ℂ)
    (hm : ℂ → Fin gm → ℂ)
    (hFp : ContinuousOn fp (plumbingAnalyticPolydisk R))
    (hGp : ContinuousOn gpFun (plumbingAnalyticPolydisk R))
    (hHp : ContinuousOn hp (plumbingParameterDisk R))
    (hFm : ContinuousOn fm (plumbingAnalyticPolydisk R))
    (hGm : ContinuousOn gmFun (plumbingAnalyticPolydisk R))
    (hHm : ContinuousOn hm (plumbingParameterDisk R))
    (hCover : ∀ᶠ t in F, ∀ x, x ∈ S t →
      x ∈ core ∨ x ∈ collar t)
    (hRadius : ∀ᶠ t in F, ∀ x, x ∈ collar t →
      0 < ‖chart t x‖ ∧
      ‖chart t x‖ ≤ R ∧
      ‖t‖ ≤ ‖chart t x‖ ^ 2)
    (hPlusChart : ∀ᶠ t in F, ∀ x, x ∈ collar t →
      ∀ i : Fin gp,
      u t x i =
        wentworthCollarPlus t (chart t x) (hp t i)
          (fp (t, chart t x + t / chart t x) i)
          (gpFun (t, chart t x + t / chart t x) i))
    (hMinusChart : ∀ᶠ t in F, ∀ x, x ∈ collar t →
      ∀ i : Fin gm,
      v t x i =
        wentworthCollarMinus t (chart t x) (hm t i)
          (fm (t, chart t x + t / chart t x) i)
          (gmFun (t, chart t x + t / chart t x) i))
    (Ucore : ℝ) (hUcore : 0 ≤ Ucore)
    (hCoreU : ∀ᶠ t in F, ∀ x, x ∈ core →
      ∀ i : Fin gp, ‖u t x i‖ ≤ Ucore)
    (hCoreV : ∀ᶠ t in F, ∀ x, x ∈ core →
      ∀ i : Fin gm, ‖v t x i‖ ≤ Ucore) :
    ∃ U : ℝ, 0 ≤ U ∧
      (∀ᶠ t in F, ∀ x, x ∈ S t →
        ∀ i : Fin gp, ‖u t x i‖ ≤ U) ∧
      (∀ᶠ t in F, ∀ x, x ∈ S t →
        ∀ i : Fin gm, ‖v t x i‖ ≤ U) := by
  obtain ⟨Uplus, hUplus, hPlusBound⟩ :=
    plumbing_analytic_coefficients_collar_uniform
      gp R hR hR1 fp gpFun hp hFp hGp hHp
  obtain ⟨Uminus, hUminus, hMinusBound⟩ :=
    plumbing_analytic_coefficients_collar_uniform
      gm R hR hR1 fm gmFun hm hFm hGm hHm
  have hCollarPlus : ∀ᶠ t in F, ∀ x, x ∈ collar t →
      ∀ i : Fin gp, ‖u t x i‖ ≤ Uplus := by
    filter_upwards [hRadius, hPlusChart] with t hrad hrep x hx i
    obtain ⟨hz, hzR, htz⟩ := hrad x hx
    rw [hrep x hx i]
    exact (hPlusBound t (chart t x) hz hzR htz i).1
  have hCollarMinus : ∀ᶠ t in F, ∀ x, x ∈ collar t →
      ∀ i : Fin gm, ‖v t x i‖ ≤ Uminus := by
    filter_upwards [hRadius, hMinusChart] with t hrad hrep x hx i
    obtain ⟨hz, hzR, htz⟩ := hrad x hx
    rw [hrep x hx i]
    exact (hMinusBound t (chart t x) hz hzR htz i).2
  let U : ℝ := max Ucore (max Uplus Uminus)
  have hCoreLe : Ucore ≤ U := le_max_left _ _
  have hPlusLe : Uplus ≤ U :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hMinusLe : Uminus ≤ U :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hWhole : ∀ᶠ t in F,
      (∀ x, x ∈ S t → ∀ i : Fin gp, ‖u t x i‖ ≤ U) ∧
      (∀ x, x ∈ S t → ∀ i : Fin gm, ‖v t x i‖ ≤ U) := by
    filter_upwards [hCover, hCoreU, hCoreV,
      hCollarPlus, hCollarMinus] with t hcov hcoreU hcoreV hcolU hcolV
    constructor
    · intro x hx i
      rcases hcov x hx with hc | hc
      · exact (hcoreU x hc i).trans hCoreLe
      · exact (hcolU x hc i).trans hPlusLe
    · intro x hx i
      rcases hcov x hx with hc | hc
      · exact (hcoreV x hc i).trans hCoreLe
      · exact (hcolV x hc i).trans hMinusLe
  refine ⟨U, hUcore.trans hCoreLe, ?_, ?_⟩
  · filter_upwards [hWhole] with t ht x hx i
    exact ht.1 x hx i
  · filter_upwards [hWhole] with t ht x hx i
    exact ht.2 x hx i

end ArithCoh.Archimedean.WentworthReverse
end
