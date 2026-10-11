import RequestProject.Faltings.Calculus.ForwardOriginalFibreAffinePresentation
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Spec

/-!
# Faltings 1984 §2: the actual finite vertical-fibre projection on STALKS

The previous forward sweep constructed a source-specific scheme isomorphism

    W_v = (E.ι ≫ C.f).fiber v
       ≅ Spec (Γ(E.D,⊤) ⊗[O_K] κ(v))

from the original DRR finite-flat effective Cartier divisor E.

A bare scheme isomorphism is INSUFFICIENT for the local intersection
kernel proof: the comparison must commute with the projection
W_v → E.D and the ring homomorphism

    Γ(E.D,⊤) → Γ(E.D,⊤) ⊗[O_K] κ(v),    b ↦ b ⊗ 1.

This module establishes that missing PROJECTION equation, reusing
Mathlib's original pullback.map / pullback.congrHom / pullbackSpecIso
compatibility; it does not create another divisor category or
second affine-fibre model.

Applying Scheme.Hom.stalkMap_comp to the resulting equation gives
the commutative square of ACTUAL stalk maps, required to transport
the full localized affine tensor-kernel theorem into the local
ring of the original fibre W_v.

The next distinct geometric step is to express the original
vertical ideal from X_v→X on the E.D stalk by the base prime
acting through C.f; the projection square here deliberately
does NOT assert that equality from an unrelated numeric pairing.

No hKernel, finite-length assumption, Green normalization,
determinant isometry, RR or Noether theorem is inserted.

SOURCE DRAFT ONLY: narrow pinned compiler / kernel checks pending.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Direct original map between the two descriptions of the real
scheme fibre, before taking its isomorphism witness.
This is exactly the map already used by
`originalHorizontal_fibreAffinePullbackIso`, exposed only so the
projection equation can be proved by the ORIGINAL
`pullback.lift_fst` rather than assuming a commuting square. -/
noncomputable def originalHorizontal_affineFibreComparison
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontalVerticalMeetingScheme C E v ⟶
      pullback
        (Spec.map (CommRingCat.ofHom
          (originalHorizontalGlobalBaseRingHom C E)))
        ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v) := by
  let f := E.ι ≫ C.f
  let g := (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v
  let f' := Spec.map (CommRingCat.ofHom
      (originalHorizontalGlobalBaseRingHom C E))
  have h : f ≫ (𝟙 _) = E.D.isoSpec.hom ≫ f' := by
    simpa only [Category.comp_id] using
      (originalHorizontal_actualBaseSpecMap C E).symm
  exact pullback.map f g f' g E.D.isoSpec.hom
    (𝟙 _) (𝟙 _) h (by simp)

/-- The ORIGINAL fibre projection to the horizontal affine
coordinate spectrum. No comparison statement is a premise:
the map was constructed with `pullback.map`, which is a lift. -/
theorem originalHorizontal_affineFibreComparison_fst
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontal_affineFibreComparison C E v ≫
      pullback.fst
        (Spec.map (CommRingCat.ofHom
          (originalHorizontalGlobalBaseRingHom C E)))
        ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v) =
      (E.ι ≫ C.f).fiberι v ≫ E.D.isoSpec.hom := by
  unfold originalHorizontal_affineFibreComparison
  simp only [Scheme.Hom.fiberι, pullback.lift_fst]

/-- No second affine presentation is constructed: the source map
above is definitionally the hom underlying the ALREADY
constructed original affine pullback isomorphism. -/
theorem originalHorizontal_affineFibreComparison_eq_hom
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontal_affineFibreComparison C E v =
      (originalHorizontal_fibreAffinePullbackIso C E v).hom := by
  rfl

/-- The canonical tensor-fibre scheme iso is OVER the actual
horizontal divisor: its tensor projection agrees with
W_v → E.D → Spec Γ(E.D).

This is a source GEOMETRIC equation, not an assumption that the
associated stalk kernels or arithmetic intersection numbers agree. -/
theorem originalHorizontal_fibreTensorSpecIso_projection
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
      (E.ι ≫ C.f).fiberι v ≫ E.D.isoSpec.hom := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
    (originalBaseSchemeResidueRingHom v).toAlgebra
  let f := Spec.map (CommRingCat.ofHom
    (originalHorizontalGlobalBaseRingHom C E))
  let g := (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v
  let g' := Spec.map (CommRingCat.ofHom
    (algebraMap (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v)))
  have hg : g = g' := (originalBaseSchemeResidue_specMap v).symm
  let a := originalHorizontal_fibreAffinePullbackIso C E v
  let b := pullback.congrHom (f₁ := f) (f₂ := f) rfl hg
  let c := pullbackSpecIso (𝓞 K) Γ(E.D, ⊤)
    ((Spec (CommRingCat.of (𝓞 K))).residueField v)
  have ha :
      a.hom ≫ pullback.fst f g =
        (E.ι ≫ C.f).fiberι v ≫ E.D.isoSpec.hom := by
    rw [← originalHorizontal_affineFibreComparison_eq_hom C E v]
    exact originalHorizontal_affineFibreComparison_fst C E v
  have hb :
      b.hom ≫ pullback.fst f g' = pullback.fst f g := by
    change (pullback.map f g f g' (𝟙 _) (𝟙 _) (𝟙 _)
      (by simp) (by simpa [hg])) ≫ pullback.fst f g' =
        pullback.fst f g
    simp only [pullback.lift_fst, Category.comp_id]
  have hc :
      c.hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom
            (R := 𝓞 K) (A := Γ(E.D, ⊤))
            (B := (Spec (CommRingCat.of (𝓞 K))).residueField v))) =
        pullback.fst f g' :=
    pullbackSpecIso_hom_fst (𝓞 K) Γ(E.D, ⊤)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v)
  change (a ≪≫ b ≪≫ c).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom
          (R := 𝓞 K) (A := Γ(E.D, ⊤))
          (B := (Spec (CommRingCat.of (𝓞 K))).residueField v))) =
      (E.ι ≫ C.f).fiberι v ≫ E.D.isoSpec.hom
  simp only [Iso.trans_hom, Category.assoc, hc, hb, ha]

/-- The ORIGINAL projection identity gives the corresponding
equality of ACTUAL scheme stalk homomorphisms at each meeting point,
by the existing contravariant `Scheme.Hom.stalkMap_comp`.

This is the missing functoriality relation required to
identify the localized affine tensor map with the original
immersion stalk map, after transport by Spec.stalkIso. -/
theorem originalHorizontal_fibreTensorSpecIso_projection_stalkMap
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
      (originalBaseSchemeResidueRingHom v).toAlgebra
    ((originalHorizontal_fibreTensorSpecIso C E v).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom
          (R := 𝓞 K) (A := Γ(E.D, ⊤))
          (B := (Spec (CommRingCat.of (𝓞 K))).residueField v)))).stalkMap z =
    ((E.ι ≫ C.f).fiberι v ≫ E.D.isoSpec.hom).stalkMap z := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
    (originalBaseSchemeResidueRingHom v).toAlgebra
  rw [originalHorizontal_fibreTensorSpecIso_projection C E v]

end ArithCoh.Faltings.Calculus
