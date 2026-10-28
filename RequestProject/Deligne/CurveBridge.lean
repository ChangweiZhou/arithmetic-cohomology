import RequestProject.Deligne.CurveCoherence
import RequestProject.Deligne.TwoChart

/-!
# The actual Čech complex of a two-open cover is the two-chart complex (D4b-1)

For an abelian sheaf with an `R`-action and a cover by two opens `W₀`, `W₁` (indices `i₀ ≠ i₁`),
`main`'s `R`-linear Čech complex `cechD0ZR : C⁰ → Ž¹` is identified with
`cech2 r₀ r₁ : F(W₀) × F(W₁) → F(W₀ ∩ W₁)` (`TwoChart.lean`). The identification uses
`c0Equiv : C⁰ ≃ F(W₀) × F(W₁)` and D1e's `z1Equiv : Ž¹ ≃ F(W₀ ∩ W₁)` (`cech_eq_cech2`). The
two-chart constructions therefore apply to the actual Čech complex of a line bundle on a scheme:
- its base change (`cech2_baseChange`);
- the divisor sequence and compatible models (`fp_ses`, `twoChart_detDivisor`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace ArithCoh.SheafCoh

namespace ArithCoh.Deligne

universe u

variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (ρ : SheafRAction R F)
  {κ : Type u} (W : κ → Opens X) {i0 i1 : κ} (hne : i0 ≠ i1) (hcov : ∀ i, i = i0 ∨ i = i1)

/-- `C⁰ = ∏ᵢ F(Wᵢ) ≃ F(W₀) × F(W₁)` for a cover by two opens. -/
def c0Equiv : RC0 ρ W ≃ₗ[R] RSec ρ (W i0) × RSec ρ (W i1) := by
  classical
  exact LinearEquiv.ofBijective
    ((LinearMap.proj i0 : RC0 ρ W →ₗ[R] _).prod (LinearMap.proj i1 : RC0 ρ W →ₗ[R] _))
    ⟨fun b b' h => by
      simp only [LinearMap.prod_apply, Pi.prod, LinearMap.coe_proj, Function.eval,
        Prod.mk.injEq] at h
      funext i
      rcases hcov i with rfl | rfl
      · exact h.1
      · exact h.2,
     fun m => ⟨Pi.single i0 m.1 + Pi.single i1 m.2, by
      simp only [LinearMap.prod_apply, Pi.prod, LinearMap.coe_proj, Function.eval, Pi.add_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (Ne.symm hne), add_zero,
        zero_add]⟩⟩

@[simp] lemma c0Equiv_apply (b : RC0 ρ W) : c0Equiv ρ W hne hcov b = (b i0, b i1) := rfl

include hne hcov in
/-- **The actual Čech complex is the two-chart complex.** -/
theorem cech_eq_cech2 (b : RC0 ρ W) :
    z1Equiv ρ W hne hcov (cechD0ZR ρ W b) =
      cech2 (rres ρ (inf_le_left : W i0 ⊓ W i1 ≤ W i0)) (rres ρ (inf_le_right : W i0 ⊓ W i1 ≤ W i1))
        (c0Equiv ρ W hne hcov b) := by
  rfl

end ArithCoh.Deligne
