import RequestProject.Faltings.Calculus.ForwardOriginalFibreProjectionStalk
import RequestProject.Faltings.Calculus.ForwardActualVerticalIdealAffine
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Faltings 1984 §2: the ORIGINAL horizontal divisor's global fibre map

We already derived a source-specific scheme isomorphism
  α : W_v ≅ Spec (B ⊗[O_K] κ(v)),
where B := Γ(E.D, ⊤) is the ACTUAL coordinate algebra of the
preexisting DRR effective relative Cartier divisor E.

The preceding geometric result proves its compatibility with the
ORIGINAL projection j : W_v→E.D:
  α.hom ≫ Spec.map (b↦b⊗1) = j ≫ E.D.isoSpec.hom.

The induced equality on GLOBAL FUNCTIONS has not yet been
made explicit. This file uses the pinned `Scheme.ΓSpecIso`
naturality and `Scheme.toSpecΓ_appTop` to construct a
commutative-ring equivalence

  Θ : Γ(W_v,⊤) ≃+* B ⊗[O_K] κ(v)

and PROVES that the original geometric restriction map
  Γ(E.D,⊤) → Γ(W_v,⊤)
corresponds, under Θ, to the ACTUAL affine tensor inclusion
  B → B ⊗[O_K] κ(v).

It follows immediately, WITHOUT an abstract hKernel condition,
that the kernel of the ORIGINAL global restriction map is the
base-change ideal
  ker(κ-base evaluation) · B.

In particular the global Cartier ideal pulled back from
the original vertical fibre, already proved to equal the true
closed immersion kernel in ForwardActualVerticalIdealAffine,
agrees with this tensor ideal on the affine horizontal divisor.

The remaining LOCAL task is to transport this global
restriction-kernel identity to the original stalk maps
using the pinned `Scheme.localRingHom_comp_stalkIso`
and `IsLocalization.ker_map`, which were already isolated
in the prior §2 forward modules. The vertical ideal on
the original X stalk is a separate geometric pullback
comparison; do NOT assert it by importing the final pairing.

No arbitrary scheme model, numerical intersection form,
self-Green metric, RR or Noether identity is passed as an
assumption. Focused Lean compilation/kernel check pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Original finite-place fibre's GLOBAL COORDINATE RING
isomorphism, obtained by applying global sections to the
already constructed source-specific scheme isomorphism
and using the PINNED Γ(Spec T) ≅ T.

There is no external affine presentation or `hIso` field. -/
noncomputable def originalHorizontal_fibreGlobalTensorIso
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    Γ(originalHorizontalVerticalMeetingScheme C E v, ⊤) ≅
      CommRingCat.of
        (letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
          originalHorizontalGlobalSectionsAlgebra C E
         letI : Algebra (𝓞 K)
            ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
          (originalBaseSchemeResidueRingHom v).toAlgebra
         Γ(E.D, ⊤) ⊗[𝓞 K]
            (Spec (CommRingCat.of (𝓞 K))).residueField v) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
    (originalBaseSchemeResidueRingHom v).toAlgebra
  let T := Γ(E.D, ⊤) ⊗[𝓞 K]
    (Spec (CommRingCat.of (𝓞 K))).residueField v
  let α := originalHorizontal_fibreTensorSpecIso C E v
  haveI : IsIso α.hom.appTop := by
    change IsIso (Scheme.Γ.map α.hom.op)
    infer_instance
  exact (asIso α.hom.appTop).symm ≪≫
    Scheme.ΓSpecIso (CommRingCat.of T)

/-- Actual compatibility of ORIGINAL global section restriction
with the actual tensor inclusion b↦b⊗1. This is a consequence
of the previously derived scheme projection equation and
ΓSpec adjunction naturality, not an independent diagram
condition or kernel equality assumption. -/
theorem originalHorizontal_fibreGlobalTensorIso_restriction
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
      (originalBaseSchemeResidueRingHom v).toAlgebra
    (((E.ι ≫ C.f).fiberι v).appTop ≫
      (originalHorizontal_fibreGlobalTensorIso C E v).hom) =
        CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom
            (R := 𝓞 K) (A := Γ(E.D, ⊤))
            (B := (Spec (CommRingCat.of (𝓞 K))).residueField v)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
    (originalBaseSchemeResidueRingHom v).toAlgebra
  let B := Γ(E.D, ⊤)
  let T := B ⊗[𝓞 K] (Spec (CommRingCat.of (𝓞 K))).residueField v
  let t : CommRingCat.of B ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := 𝓞 K) (A := B)
      (B := (Spec (CommRingCat.of (𝓞 K))).residueField v))
  let α := originalHorizontal_fibreTensorSpecIso C E v
  let j := (E.ι ≫ C.f).fiberι v
  have hproj : α.hom ≫ Spec.map t = j ≫ E.D.isoSpec.hom :=
    originalHorizontal_fibreTensorSpecIso_projection C E v
  have hs : (Spec.map t).appTop ≫ α.hom.appTop =
      E.D.isoSpec.hom.appTop ≫ j.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using
      congrArg (fun h : originalHorizontalVerticalMeetingScheme C E v ⟶
          Spec (CommRingCat.of B) => h.appTop) hproj
  have hΓ :
      (Spec.map t).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of T)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom ≫ t :=
    Scheme.ΓSpecIso_naturality t
  have hB : E.D.isoSpec.hom.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom :=
    Scheme.toSpecΓ_appTop E.D
  let φ := originalHorizontal_fibreGlobalTensorIso C E v
  change j.appTop ≫ φ.hom = t
  haveI : IsIso α.hom.appTop := by
    change IsIso (Scheme.Γ.map α.hom.op)
    infer_instance
  have hφ : φ.hom = inv α.hom.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of T)).hom := rfl
  rw [hφ]
  have h₁ :
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom ≫
        j.appTop ≫ inv α.hom.appTop =
      (Spec.map t).appTop := by
    calc
      _ = ((Spec.map t).appTop ≫ α.hom.appTop) ≫
            inv α.hom.appTop := by
          rw [hs, hB]
      _ = (Spec.map t).appTop := by
          simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have h₂ : j.appTop ≫ inv α.hom.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Spec.map t).appTop := by
    rw [← h₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [h₂, Category.assoc, hΓ, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- Exact ORIGINAL affine horizontal-divisor Cartier kernel:
the restriction Γ(E)→Γ(W_v) has kernel the tensor base-change
kernel, via the derived global coordinate isomorphism.

No kernel comparison or arithmetic pairing is an input.
The algebraic tensor kernel itself has already been proved
without flatness or regularity in ForwardVerticalTensorKernel. -/
theorem originalHorizontal_fibreGlobalKernel_eq_tensorKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
      (originalBaseSchemeResidueRingHom v).toAlgebra
    RingHom.ker (((E.ι ≫ C.f).fiberι v).appTop).hom =
      RingHom.ker
        (Algebra.TensorProduct.includeLeftRingHom
          (R := 𝓞 K) (A := Γ(E.D, ⊤))
          (B := (Spec (CommRingCat.of (𝓞 K))).residueField v)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
    (originalBaseSchemeResidueRingHom v).toAlgebra
  let φ := originalHorizontal_fibreGlobalTensorIso C E v
  have hinj : Function.Injective φ.hom.hom :=
    (ConcreteCategory.bijective_of_isIso φ.hom).1
  have hcompat :
      ((E.ι ≫ C.f).fiberι v).appTop ≫ φ.hom =
        CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom
            (R := 𝓞 K) (A := Γ(E.D, ⊤))
            (B := (Spec (CommRingCat.of (𝓞 K))).residueField v)) :=
    originalHorizontal_fibreGlobalTensorIso_restriction C E v
  rw [← RingHom.ker_comp_of_injective
    (((E.ι ≫ C.f).fiberι v).appTop).hom hinj]
  simpa only [CommRingCat.hom_comp, CommRingCat.ofHom_hom] using
    congrArg (fun h => RingHom.ker h.hom) hcompat

end ArithCoh.Faltings.Calculus
