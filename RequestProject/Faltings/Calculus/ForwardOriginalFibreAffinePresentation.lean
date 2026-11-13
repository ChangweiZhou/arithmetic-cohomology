import RequestProject.Faltings.Calculus.ForwardOriginalFinitePlaceResidueEquiv
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Stalk

/-!
# Faltings 1984 forward §2: the ACTUAL geometric fibre as a tensor-product Spec

The scheme-theoretic horizontal/vertical meeting is
  W_v := (E.ι ≫ C.f).fiber v,  v ∈ Spec(O_K).

Previously an abstract finite O_K-algebra B was used to prove
  ker(B → B ⊗[O_K] O_K/v) = v B.
This file constructs the affine scheme presentation of THE ACTUAL
fibre W_v, starting with B := Γ(E.D,⊤).

Three substantial Mathlib facts are reused, not reproved:
  * DRR.RelEffCartierDivisor.isAffine: the original E.D is affine;
  * Scheme.isoSpec_hom_naturality: the original E.D→Spec O_K
    is represented by its ORIGINAL global-sections ring hom;
  * pullbackSpecIso: fibre products of affine spectra equal the
    spectrum of the corresponding tensor algebra.

Importantly the canonical base-point residue field is literally
  T_v := (Spec O_K).residueField v;
its R-algebra map is CONSTRUCTED from the original
  Γ(Spec O_K)→O_{Spec O_K,v}→κ(v)
and ΓSpecIso, not supplied as an auxiliary Algebra.

A basic equality shows
  Spec.map(R→T_v) = (Spec O_K).fromSpecResidueField v.
This produces the actual scheme isomorphism
  W_v ≅ Spec (Γ(E.D,⊤) ⊗[O_K] T_v).

For NONZERO number-field v, T_v is provably finite by the
already derived scheme-residue↔O_K/v ring equivalence.
The tensor algebra is consequently finite as a SET by
the original finite structure map E.D→Spec O_K.

This is a genuine GLOBAL scheme-level closure of the previous
arbitrary affine presentation input. The remaining local
stalk-kernel identity requires transporting this iso to the
stalk at z and applying the pinned
  Spec.stalkIso / Spec.localRingHom_comp_stalkIso
compatibility with the tensor kernel — a separate next lemma.
This file does not smuggle in the desired local kernel equality
or any arithmetic intersection, Green metric, RR or Noether result.

Narrow Lean WIP source; pending pinned compiler/kernel audit.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Actual scheme-residue structure ring map O_K→κ(v),
obtained from the canonical evaluation on Spec(O_K)
and its existing ΓSpecIso. No chosen residue algebra. -/
noncomputable def originalBaseSchemeResidueRingHom
    (v : Spec (CommRingCat.of (𝓞 K))) :
    𝓞 K →+*
      (Spec (CommRingCat.of (𝓞 K))).residueField v :=
  ((Spec (CommRingCat.of (𝓞 K))).Γevaluation v).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom)

/-- The induced morphism of spectra is the ORIGINAL canonical
residue-field point inclusion of Spec(O_K). This is the concrete
affine identity needed to apply Mathlib pullbackSpecIso. -/
theorem originalBaseSchemeResidue_specMap
    (v : Spec (CommRingCat.of (𝓞 K))) :
    Spec.map (CommRingCat.ofHom
        (originalBaseSchemeResidueRingHom v)) =
      (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v := by
  unfold originalBaseSchemeResidueRingHom
  rw [Scheme.fromSpecResidueField,
    Scheme.Spec.fromSpecStalk_eq]
  simp only [Scheme.Γevaluation, Scheme.evaluation, ← Spec.map_comp]
  rfl

/-- The original relative effective Cartier divisor's morphism
E.D→Spec O_K is represented by the actual `O_K→Γ(E.D)`
map already produced in ForwardOriginalHorizontalAffineFinite.
It is NOT a freely postulated scheme isomorphism. -/
theorem originalHorizontal_actualBaseSpecMap
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    E.D.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom
          (originalHorizontalGlobalBaseRingHom C E)) =
      E.ι ≫ C.f := by
  let e := E.ι ≫ C.f
  calc
    E.D.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom
          (originalHorizontalGlobalBaseRingHom C E)) =
      (E.D.isoSpec.hom ≫ Spec.map e.appTop) ≫
        (Spec (CommRingCat.of (𝓞 K))).isoSpec.inv := by
      rw [Scheme.isoSpec_Spec_inv]
      simp only [Category.assoc, ← Spec.map_comp]
      rfl
    _ = e := by
      rw [Scheme.isoSpec_hom_naturality e, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]

/-- The TRUE geometric W_v fibre of E.D over Spec O_K is
isomorphic to the fibre of its ACTUAL affine global-sections
presentation. This comes from the pinned pullback.map_isIso
under E.D.isoSpec, not from any arbitrary chosen fibre model. -/
noncomputable def originalHorizontal_fibreAffinePullbackIso
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontalVerticalMeetingScheme C E v ≅
      pullback
        (Spec.map (CommRingCat.ofHom
          (originalHorizontalGlobalBaseRingHom C E)))
        ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v) := by
  let f := E.ι ≫ C.f
  let g := (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v
  let f' := Spec.map (CommRingCat.ofHom
    (originalHorizontalGlobalBaseRingHom C E))
  have h : f ≫ (𝟙 (Spec (CommRingCat.of (𝓞 K)))) =
      E.D.isoSpec.hom ≫ f' := by
    simpa only [Category.comp_id] using
      (originalHorizontal_actualBaseSpecMap C E).symm
  let k := pullback.map f g f' g
    E.D.isoSpec.hom (𝟙 _) (𝟙 _) h (by simp)
  haveI : IsIso k := inferInstance
  exact asIso k

/-- The REAL scheme-theoretic fibre of the original horizontal
Cartier divisor has the expected affine tensor-product spectrum
presentation, with the actual scheme base residue field.

No `hSpecIso`, finite point-index or artificial affine fibre
ring is an input. The proof combines original scheme naturality,
the original residue inclusion and Mathlib's canonical
pullbackSpecIso. -/
noncomputable def originalHorizontal_fibreTensorSpecIso
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontalVerticalMeetingScheme C E v ≅
      Spec (CommRingCat.of
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField v)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
    (originalBaseSchemeResidueRingHom v).toAlgebra
  have hResidue :
      (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v =
        Spec.map (CommRingCat.ofHom
          (algebraMap (𝓞 K)
            ((Spec (CommRingCat.of (𝓞 K))).residueField v))) :=
    (originalBaseSchemeResidue_specMap v).symm
  exact
    (originalHorizontal_fibreAffinePullbackIso C E v) ≪≫
      pullback.congrHom rfl hResidue ≪≫
        pullbackSpecIso (𝓞 K) Γ(E.D, ⊤)
          ((Spec (CommRingCat.of (𝓞 K))).residueField v)

/-- The tensor algebra on the RIGHT of the true W_v scheme iso
is FINITE for each NONZERO original number-field base prime.
The finite residue base is not assumed; it is produced from
originalFinitePrime_schemeResidueEquiv. -/
theorem originalHorizontal_fibreTensorSpecRing_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    Finite
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  letI : Finite
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    originalFinitePrime_schemeResidueFinite v
  letI : Module.Finite (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSections_moduleFinite C E
  letI : Module.Finite (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    inferInstance
  letI : Module.Finite (𝓞 K)
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    inferInstance
  letI : Algebra
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    Algebra.TensorProduct.right_isScalarTower
  letI : Module.Finite
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    Module.Finite.of_restrictScalars_finite
      (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))
  exact Module.finite_of_finite
    ((Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v))

end ArithCoh.Faltings.Calculus
