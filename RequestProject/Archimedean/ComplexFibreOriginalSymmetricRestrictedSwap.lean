import RequestProject.Archimedean.ComplexFibreOriginalSymmetricInvariantOpenCover
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict

/-!
# The ACTUAL original swap descends to each invariant principal open

For a genuine scheme automorphism τ:X→X with τ²=id and a TRUE
scheme open O⊆X satisfying τ⁻¹(O)=O, the actual open immersion
O.ι:O.toScheme→X has a unique lift
  τ_O : O.toScheme→O.toScheme
with τ_O ≫ O.ι = O.ι ≫ τ.

This source constructs that lift from the PINNED
IsOpenImmersion.lift universal property, proves τ_O²=id
by monicity of O.ι, and proves equivariance of the ACTUAL
structure-sheaf restriction map:
   res(τ^*a) = τ_O^*(res(a))
as equality in Γ(O,⊤), not a scalar/pointwise evaluation claim.

It specializes these constructions to the REAL Faltings
chart X=B_U=U×_(Spec C)U, to its genuine factor-exchange
τ_U, and to the actual principal open D(Nτ(a)) from the
previous iteration. The restriction ring map is literally
O.ι.appTop.hom. It is not an invented localization carrier.

The remaining next leaf is installing the C-algebra and
the canonical universal IsLocalization.Away comparison for
these exact sheaf section maps, then gluing the quotient
sheaves across arbitrary original overlaps. No global Sym²
or descent of the finite double divisor is asserted here.

Source-only proof candidate U; no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- A swap-stable ACTUAL open has a genuine lift of the
scheme involution, not just a point-set action. -/
theorem originalSchemeStableOpen_swap_range
    {X : Scheme} (τ : X ⟶ X)
    (O : X.Opens) (hO : τ ⁻¹ᵁ O = O) :
    Set.range (O.ι ≫ τ) ⊆ Set.range O.ι := by
  rintro _ ⟨x, rfl⟩
  have hx : (O.ι x) ∈ O := x.property
  have hx' : τ (O.ι x) ∈ O := by
    have h : (O.ι x) ∈ τ ⁻¹ᵁ O := by
      rw [hO]
      exact hx
    exact h
  exact ⟨⟨τ (O.ι x), hx'⟩, by simp⟩

/-- Restriction of an ORIGINAL scheme involution to
any genuine stable open, constructed categorically. -/
def originalSchemeStableOpenSwap
    {X : Scheme} (τ : X ⟶ X)
    (O : X.Opens) (hO : τ ⁻¹ᵁ O = O) :
    O.toScheme ⟶ O.toScheme :=
  IsOpenImmersion.lift O.ι (O.ι ≫ τ)
    (originalSchemeStableOpen_swap_range τ O hO)

/-- The real scheme-theoretic open-restriction square. -/
theorem originalSchemeStableOpenSwap_fac
    {X : Scheme} (τ : X ⟶ X)
    (O : X.Opens) (hO : τ ⁻¹ᵁ O = O) :
    originalSchemeStableOpenSwap τ O hO ≫ O.ι =
      O.ι ≫ τ :=
  IsOpenImmersion.lift_fac _ _ _

/-- The restricted map is itself a genuine involution
whenever the original automorphism is one. In particular
this includes original nonreduced affine schemes. -/
theorem originalSchemeStableOpenSwap_involutive
    {X : Scheme} (τ : X ⟶ X)
    (hτ : τ ≫ τ = 𝟙 X)
    (O : X.Opens) (hO : τ ⁻¹ᵁ O = O) :
    originalSchemeStableOpenSwap τ O hO ≫
      originalSchemeStableOpenSwap τ O hO =
        𝟙 O.toScheme := by
  let j := O.ι
  let σ := originalSchemeStableOpenSwap τ O hO
  apply (cancel_mono j).1
  calc
    (σ ≫ σ) ≫ j = σ ≫ (j ≫ τ) := by
      rw [Category.assoc, originalSchemeStableOpenSwap_fac]
    _ = (σ ≫ j) ≫ τ := by rw [Category.assoc]
    _ = (j ≫ τ) ≫ τ := by
      rw [originalSchemeStableOpenSwap_fac]
    _ = j := by rw [Category.assoc, hτ]; simp
    _ = (𝟙 _) ≫ j := by simp

/-- GENUINE functoriality of original structure-sheaf restriction
with the restricted involution, including nilpotents. -/
theorem originalSchemeStableOpenSwap_appTop
    {X : Scheme} (τ : X ⟶ X)
    (O : X.Opens) (hO : τ ⁻¹ᵁ O = O)
    (a : Γ(X, ⊤)) :
    (O.ι.appTop.hom) (τ.appTop.hom a) =
      (originalSchemeStableOpenSwap τ O hO).appTop.hom
        (O.ι.appTop.hom a) := by
  have h := congrArg (fun f : O.toScheme ⟶ X => f.appTop.hom a)
    (originalSchemeStableOpenSwap_fac τ O hO)
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h.symm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)
  (a : complexFibreOriginalSymmetricOrderedChartRing C σ U)

/-- On the ACTUAL original norm-principal chart, restrict the
literal original factor-exchange scheme morphism itself. -/
def complexFibreOriginalSymmetricNormOpenSchemeSwap :
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme ⟶
      (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme :=
  originalSchemeStableOpenSwap
    (complexFibreOriginalSymmetricOrderedChartSwap C σ U)
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a)
    (complexFibreOriginalSymmetricChartOrbitNormOpen_swap_fixed C σ U a)

/-- This is a TRUE scheme involution of the original
Zariski-open subscheme, not an arbitrary ring map. -/
theorem complexFibreOriginalSymmetricNormOpenSchemeSwap_involutive :
    complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U a ≫
      complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U a =
      𝟙 (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme :=
  originalSchemeStableOpenSwap_involutive
    (complexFibreOriginalSymmetricOrderedChartSwap C σ U)
    (complexFibreOriginalSymmetricOrderedChartSwap_involutive C σ U)
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a)
    (complexFibreOriginalSymmetricChartOrbitNormOpen_swap_fixed C σ U a)

/-- The exact ORIGINAL scheme-open restriction map
O.ι.appTop intertwines the original global scheme swap
and the restricted original swap on local sections. -/
theorem complexFibreOriginalSymmetricNormOpenSwap_sections
    (b : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    let B := complexFibreOriginalSymmetricOrderedChart C σ U
    let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
    (O.ι.appTop.hom)
        ((complexFibreOriginalSymmetricOrderedChartSwap C σ U).appTop.hom b) =
      (complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U a).appTop.hom
        (O.ι.appTop.hom b) :=
  originalSchemeStableOpenSwap_appTop
    (complexFibreOriginalSymmetricOrderedChartSwap C σ U)
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a)
    (complexFibreOriginalSymmetricChartOrbitNormOpen_swap_fixed C σ U a) b

end ArithCoh.Archimedean
