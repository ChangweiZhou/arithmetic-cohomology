import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSwap
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSections
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.Ideal.Maps

/-!
# Genuine original universal double-divisor swap

Let B = X_ℂ × X_ℂ, T = X_ℂ × B and D = V(ker(s₁) * ker(s₂))
be the actual original schemes already constructed in the predecessor files.

We prove the missing scheme-level equivariance of the IDEAL PRODUCT under
the actual involution of T covering the transposition of B; then use the
closed-subscheme lifting theorem to construct an involution of the genuine
D, not an involution of a chosen quadratic-algebra surrogate.

The essential algebraic input is that the scheme-theoretic ideal-sheaf
map along an ISOMORPHISM preserves multiplication. The proof descends to
all affine opens and uses the actual ring equivalence on section algebras.
On the collision diagonal the product ideal remains nonreduced.

SOURCE-ONLY proof candidate. No Lean, Lake, CI or axiom certification run.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- Under an actual scheme isomorphism, the direct transport of GLOBAL
quasi-coherent ideal sheaves preserves their product. The proof uses
actual affine coordinate algebras and not only topological support. -/
theorem originalSchemeIsoIdealMap_mul
    {X Y : Scheme} (f : X ⟶ Y) [IsIso f]
    (I J : X.IdealSheafData) :
    (I * J).map f = I.map f * J.map f := by
  letI : IsAffineHom f := inferInstance
  apply Scheme.IdealSheafData.ext
  funext U
  change ((I * J).map f).ideal U =
    (I.map f).ideal U * (J.map f).ideal U
  rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom (I * J) f U,
    Scheme.IdealSheafData.ideal_map_of_isAffineHom I f U,
    Scheme.IdealSheafData.ideal_map_of_isAffineHom J f U]
  let V : X.affineOpens := ⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩
  change (I.ideal V * J.ideal V).comap (f.app U.1).hom =
    (I.ideal V).comap (f.app U.1).hom *
      (J.ideal V).comap (f.app U.1).hom
  let e := RingEquiv.ofBijective (f.app U.1).hom
    (ConcreteCategory.bijective_of_isIso (f.app U.1))
  simpa only [Ideal.map_symm] using
    (Ideal.map_mul e.symm (I.ideal V) (J.ideal V))

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Both tautological original sections, not only the first, are exchanged
by the actual scheme automorphism of the original pulled-back curve. -/
theorem complexFibreOriginalOrderedSections_swap_reverse :
    complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalOrderedDoubleSectionSecond C σ =
    complexFibreOriginalOrderedDoubleSectionFirst C σ ≫
      complexFibreOriginalOrderedDoubleTotalSwap C σ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc,
      complexFibreOriginalOrderedDoubleTotalSwap_first]
    simp only [complexFibreOriginalOrderedDoubleSectionFirst,
      complexFibreOriginalOrderedDoubleSectionSecond,
      pullback.lift_fst]
    exact complexFibreOriginalOrderedPairSwap_second C σ
  · change _ ≫ _ ≫ complexFibreOriginalOrderedDoubleProjection C σ =
      _ ≫ _ ≫ complexFibreOriginalOrderedDoubleProjection C σ
    rw [complexFibreOriginalOrderedDoubleTotalSwap_projection]
    simp [complexFibreOriginalOrderedDoubleSectionFirst,
      complexFibreOriginalOrderedDoubleSectionSecond,
      complexFibreOriginalOrderedDoubleProjection]

/-- The TRUE first section's scheme-theoretic kernel is transported
to the second, including their coincident nilpotent fibre. -/
theorem complexFibreOriginalOrderedFirstKernel_swapMap :
    ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker).map
        (complexFibreOriginalOrderedDoubleTotalSwap C σ) =
      (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker := by
  letI : IsIso (complexFibreOriginalOrderedPairSwap C σ) :=
    IsIso.mk ⟨complexFibreOriginalOrderedPairSwap C σ,
      complexFibreOriginalOrderedPairSwap_involutive C σ,
      complexFibreOriginalOrderedPairSwap_involutive C σ⟩
  rw [Scheme.IdealSheafData.map_ker]
  calc
    (complexFibreOriginalOrderedDoubleSectionFirst C σ ≫
        complexFibreOriginalOrderedDoubleTotalSwap C σ).ker =
      (complexFibreOriginalOrderedPairSwap C σ ≫
        complexFibreOriginalOrderedDoubleSectionSecond C σ).ker := by
          rw [complexFibreOriginalOrderedSections_swap_reverse]
    _ = (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker :=
      Scheme.Hom.ker_comp_of_isIso _ _

/-- The second ORIGINAL section kernel is transported to the first. -/
theorem complexFibreOriginalOrderedSecondKernel_swapMap :
    ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker).map
        (complexFibreOriginalOrderedDoubleTotalSwap C σ) =
      (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker := by
  letI : IsIso (complexFibreOriginalOrderedPairSwap C σ) :=
    IsIso.mk ⟨complexFibreOriginalOrderedPairSwap C σ,
      complexFibreOriginalOrderedPairSwap_involutive C σ,
      complexFibreOriginalOrderedPairSwap_involutive C σ⟩
  rw [Scheme.IdealSheafData.map_ker]
  calc
    (complexFibreOriginalOrderedDoubleSectionSecond C σ ≫
        complexFibreOriginalOrderedDoubleTotalSwap C σ).ker =
      (complexFibreOriginalOrderedPairSwap C σ ≫
        complexFibreOriginalOrderedDoubleSectionFirst C σ).ker := by
          rw [complexFibreOriginalOrderedSections_swap]
    _ = (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker :=
      Scheme.Hom.ker_comp_of_isIso _ _

/-- The ACTUAL global original doubled-point ideal product is invariant
under the original factor transposition, at the scheme-theoretic level. -/
theorem complexFibreOriginalOrderedDoubleIdeal_swapMap :
    (complexFibreOriginalOrderedDoubleIdeal C σ).map
        (complexFibreOriginalOrderedDoubleTotalSwap C σ) =
      complexFibreOriginalOrderedDoubleIdeal C σ := by
  letI : IsIso (complexFibreOriginalOrderedDoubleTotalSwap C σ) :=
    IsIso.mk ⟨complexFibreOriginalOrderedDoubleTotalSwap C σ,
      complexFibreOriginalOrderedDoubleTotalSwap_involutive C σ,
      complexFibreOriginalOrderedDoubleTotalSwap_involutive C σ⟩
  change (((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker *
    (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker).map
      (complexFibreOriginalOrderedDoubleTotalSwap C σ)) =
    (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker *
      (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker
  rw [originalSchemeIsoIdealMap_mul,
    complexFibreOriginalOrderedFirstKernel_swapMap,
    complexFibreOriginalOrderedSecondKernel_swapMap]
  exact mul_comm _ _

/-- Construct the involution of the genuine universal length-two CLOSED
SUBSCHEME D, via the actual invariant product ideal and Mathlib's
scheme-theoretic subscheme-map construction. -/
noncomputable def complexFibreOriginalOrderedDoubleSchemeSwap :
    complexFibreOriginalOrderedDoubleScheme C σ ⟶
      complexFibreOriginalOrderedDoubleScheme C σ :=
  Scheme.IdealSheafData.subschemeMap
    (complexFibreOriginalOrderedDoubleIdeal C σ)
    (complexFibreOriginalOrderedDoubleIdeal C σ)
    (complexFibreOriginalOrderedDoubleTotalSwap C σ)
    (by rw [complexFibreOriginalOrderedDoubleIdeal_swapMap])

/-- The induced D-automorphism actually commutes with the closed
immersion into the ORIGINAL relative total curve. -/
theorem complexFibreOriginalOrderedDoubleSchemeSwap_immersion :
    complexFibreOriginalOrderedDoubleSchemeSwap C σ ≫
      complexFibreOriginalOrderedDoubleImmersion C σ =
    complexFibreOriginalOrderedDoubleImmersion C σ ≫
      complexFibreOriginalOrderedDoubleTotalSwap C σ :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

/-- The genuine original double-divisor involution lies over the
transposition of the original ordered parameter scheme. -/
theorem complexFibreOriginalOrderedDoubleSchemeSwap_base :
    complexFibreOriginalOrderedDoubleSchemeSwap C σ ≫
      complexFibreOriginalOrderedDoubleToParameters C σ =
    complexFibreOriginalOrderedDoubleToParameters C σ ≫
      complexFibreOriginalOrderedPairSwap C σ := by
  rw [complexFibreOriginalOrderedDoubleToParameters, ← Category.assoc,
    complexFibreOriginalOrderedDoubleSchemeSwap_immersion, Category.assoc,
    complexFibreOriginalOrderedDoubleTotalSwap_projection, Category.assoc]

/-- Twice exchanging the factors is the identity on the genuine
closed subscheme, even over the nonreduced diagonal. -/
theorem complexFibreOriginalOrderedDoubleSchemeSwap_involutive :
    complexFibreOriginalOrderedDoubleSchemeSwap C σ ≫
      complexFibreOriginalOrderedDoubleSchemeSwap C σ =
    𝟙 (complexFibreOriginalOrderedDoubleScheme C σ) := by
  let j := complexFibreOriginalOrderedDoubleImmersion C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  apply (cancel_mono j).1
  calc
    (complexFibreOriginalOrderedDoubleSchemeSwap C σ ≫
        complexFibreOriginalOrderedDoubleSchemeSwap C σ) ≫ j =
      complexFibreOriginalOrderedDoubleSchemeSwap C σ ≫
        (j ≫ complexFibreOriginalOrderedDoubleTotalSwap C σ) := by
          rw [Category.assoc,
            complexFibreOriginalOrderedDoubleSchemeSwap_immersion]
    _ =
      (j ≫ complexFibreOriginalOrderedDoubleTotalSwap C σ) ≫
        complexFibreOriginalOrderedDoubleTotalSwap C σ := by
          rw [← Category.assoc,
            complexFibreOriginalOrderedDoubleSchemeSwap_immersion]
    _ = j := by
          rw [Category.assoc,
            complexFibreOriginalOrderedDoubleTotalSwap_involutive]
          simp
    _ = (𝟙 _) ≫ j := by simp

/-- The ACTUAL first incidence section transforms to the second
incidence section under the lifted involution, as scheme morphisms. -/
theorem complexFibreOriginalOrderedDoubleFirstSection_swap :
    complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalOrderedDoubleFirstSection C σ =
    complexFibreOriginalOrderedDoubleSecondSection C σ ≫
      complexFibreOriginalOrderedDoubleSchemeSwap C σ := by
  let j := complexFibreOriginalOrderedDoubleImmersion C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  apply (cancel_mono j).1
  calc
    (complexFibreOriginalOrderedPairSwap C σ ≫
        complexFibreOriginalOrderedDoubleFirstSection C σ) ≫ j =
      complexFibreOriginalOrderedPairSwap C σ ≫
        complexFibreOriginalOrderedDoubleSectionFirst C σ := by
          rw [Category.assoc,
            complexFibreOriginalOrderedDoubleFirstSection_fac]
    _ = complexFibreOriginalOrderedDoubleSectionSecond C σ ≫
          complexFibreOriginalOrderedDoubleTotalSwap C σ :=
      complexFibreOriginalOrderedSections_swap C σ
    _ =
      (complexFibreOriginalOrderedDoubleSecondSection C σ ≫
        complexFibreOriginalOrderedDoubleSchemeSwap C σ) ≫ j := by
          rw [Category.assoc,
            complexFibreOriginalOrderedDoubleSchemeSwap_immersion,
            ← Category.assoc,
            complexFibreOriginalOrderedDoubleSecondSection_fac]

/-- Converse exchange of the other actual incidence section. -/
theorem complexFibreOriginalOrderedDoubleSecondSection_swap :
    complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalOrderedDoubleSecondSection C σ =
    complexFibreOriginalOrderedDoubleFirstSection C σ ≫
      complexFibreOriginalOrderedDoubleSchemeSwap C σ := by
  let j := complexFibreOriginalOrderedDoubleImmersion C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  apply (cancel_mono j).1
  calc
    (complexFibreOriginalOrderedPairSwap C σ ≫
        complexFibreOriginalOrderedDoubleSecondSection C σ) ≫ j =
      complexFibreOriginalOrderedPairSwap C σ ≫
        complexFibreOriginalOrderedDoubleSectionSecond C σ := by
          rw [Category.assoc,
            complexFibreOriginalOrderedDoubleSecondSection_fac]
    _ = complexFibreOriginalOrderedDoubleSectionFirst C σ ≫
          complexFibreOriginalOrderedDoubleTotalSwap C σ :=
      complexFibreOriginalOrderedSections_swap_reverse C σ
    _ =
      (complexFibreOriginalOrderedDoubleFirstSection C σ ≫
        complexFibreOriginalOrderedDoubleSchemeSwap C σ) ≫ j := by
          rw [Category.assoc,
            complexFibreOriginalOrderedDoubleSchemeSwap_immersion,
            ← Category.assoc,
            complexFibreOriginalOrderedDoubleFirstSection_fac]

end ArithCoh.Archimedean
