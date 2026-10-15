module

public import RequestProject.BaseLinear.SchemeAction
public import RequestProject.SheafCohomology.H0SectionsCore

/-!
# Genuine derived sheaf H⁰ equals sections, WITH the actual base-ring action

The arithmetic cohomology repository already has the fully constructed
`SheafCoh.H0AddEquiv F U : F.H' 0 U ≃+ F(U)` and its exact
naturality in the coefficient sheaf `H0AddEquiv_comp_mk₀`.

This is precisely the missing bridge between:
  * the DRR Ext-based H⁰ in the original Cartier insertion LES;
  * literal `Γ(Z,L)` over the actual finite affine zero-cycle Z.

We promote that PRE-EXISTING additive equivalence to a k-linear
equivalence using the original base action `baseAct φ L`. The
required linearity is exactly the proved naturality applied to the
scalar endomorphism (which the existing SchemeAction defines
sectionwise as multiplication by `φ(r)`).

No new cohomology theory, Čech comparison, abstract H⁰ module,
or arbitrary scalar action is introduced. This construction works
over any commutative base ring R and any scheme, without
properness or affineness.

This file is a source candidate; no Lean/Lake/kernel/CI acceptance.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh

namespace ArithCoh.Faltings.Calculus

/-- The exact original base-ring-linear H⁰-to-sections comparison.
The scalar action on literal sections is the one induced by the
SAME ring hom φ:R→Γ(X,O_X); the R-module action on Ext H⁰ is
the pre-existing `baseAction φ L`, not a chosen vector space. -/
noncomputable def originalDerivedH0_sectionsLinearEquiv
    {X : Scheme.{0}} {R : Type} [CommRing R]
    (φ : R →+* Γ(X, ⊤)) (L : X.Modules) :
    letI : Module R Γ(L, ⊤) := Module.compHom Γ(L, ⊤) φ
    HR φ L 0 ≃ₗ[R] Γ(L, ⊤) := by
  letI : Module R Γ(L, ⊤) := Module.compHom Γ(L, ⊤) φ
  let e := H0AddEquiv (modAb L) (⊤ : X.Opens)
  refine { e with map_smul' := ?_ }
  intro r z
  have h := H0AddEquiv_comp_mk₀ (U := (⊤ : X.Opens))
    z (baseAct φ L r)
  change e (H'map (baseAct φ L r) 0 ⊤ z) =
    (φ r) • e z
  simpa only [e, H'map_apply, baseAct_app] using h

end ArithCoh.Faltings.Calculus
