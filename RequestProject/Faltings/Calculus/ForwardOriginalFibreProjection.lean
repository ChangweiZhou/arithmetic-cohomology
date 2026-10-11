import RequestProject.Faltings.Calculus.ForwardSpecStalkKernelBridge
import RequestProject.Faltings.Calculus.ForwardOriginalFibreAffinePresentation

/-!
# Faltings forward §2: naturality of the actual finite-fibre affine presentation

The original DRR effective horizontal Cartier divisor E has finite
structure morphism e : E.D -> Spec O_K. Earlier work constructed

  W_v = fiber(e,v) ~= Spec(Γ(E.D) tensor_{O_K} κ(v)).

A scheme isomorphism alone does not identify the immersion W_v -> E.D
with the affine tensor morphism. Here we explicitly target the missing
commutative *first-projection square*. The calculation is categorical:
pullback.map is defined using pullback.lift, and
pullbackSpecIso_hom_fst is already in pinned Mathlib.

Once these projection equalities are kernel-checked, use
Scheme.Hom.stalkMap_comp and the scheme-iso stalk isomorphisms
to transport ForwardSpecStalkKernelBridge from Spec to W_v -> E.D.
The further surface-to-horizontal ideal map identification remains a
separate non-circular step.

This is Lean WIP SOURCE, not a successful compilation receipt.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- First projection compatibility for the ACTUAL original Cartier
fibre after replacing E.D by its original affine global-sections Spec.
No selected point, numeric pairing or kernel hypothesis is used. -/
theorem originalHorizontal_fibreAffinePullbackIso_firstProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    (originalHorizontal_fibreAffinePullbackIso C E v).hom ≫
      pullback.fst
        (Spec.map (CommRingCat.ofHom
          (originalHorizontalGlobalBaseRingHom C E)))
        ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v) =
      (originalHorizontalCartierToBase C E).fiberι v ≫
        E.D.isoSpec.hom := by
  unfold originalHorizontal_fibreAffinePullbackIso
  simp only [asIso_hom, pullback.map, pullback.lift_fst,
    originalHorizontalVerticalMeetingScheme,
    originalHorizontalCartierToBase, Scheme.Hom.fiberι]

/-- First projection compatibility for the FULL, source-specific
tensor-product Spec isomorphism

  W_v ~= Spec(Γ(E.D) tensor_{O_K} κ(v)),

showing the map of schemes is the ORIGINAL fibre inclusion
followed by E.D.isoSpec, rather than merely an abstract iso of rings. -/
theorem originalHorizontal_fibreTensorSpecIso_firstProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
      (originalBaseSchemeResidueRingHom v).toAlgebra
    (originalHorizontal_fibreTensorSpecIso C E v).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom
            (R := 𝓞 K) (A := Γ(E.D, ⊤))
            (B := (Spec (CommRingCat.of (𝓞 K))).residueField v))) =
      (originalHorizontalCartierToBase C E).fiberι v ≫
        E.D.isoSpec.hom := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
    (originalBaseSchemeResidueRingHom v).toAlgebra
  dsimp only
  change
    (((originalHorizontal_fibreAffinePullbackIso C E v) ≪≫
      pullback.congrHom rfl
        (originalBaseSchemeResidue_specMap v).symm ≪≫
        pullbackSpecIso (𝓞 K) Γ(E.D, ⊤)
          ((Spec (CommRingCat.of (𝓞 K))).residueField v)).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom
          (R := 𝓞 K) (A := Γ(E.D, ⊤))
          (B := (Spec (CommRingCat.of (𝓞 K))).residueField v)))) =
      (originalHorizontalCartierToBase C E).fiberι v ≫
        E.D.isoSpec.hom
  simp only [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst]
  simpa only [pullback.congrHom_hom, asIso_hom,
    pullback.map, pullback.lift_fst, Category.comp_id,
    Category.id_comp, Category.assoc] using
      originalHorizontal_fibreAffinePullbackIso_firstProjection C E v

end ArithCoh.Faltings.Calculus
