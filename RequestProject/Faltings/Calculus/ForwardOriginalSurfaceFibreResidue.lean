import RequestProject.Faltings.Calculus.ForwardOriginalSurfaceFibreLocalLength
import RequestProject.Faltings.Calculus.ForwardOriginalFibreResidueFinite
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Faltings §2: the original surface and affine fibre have the SAME residue field

For a genuine horizontal/vertical intersection point z of the original
surface X at a finite prime v, let
  W_v = (E.ι ≫ C.f).fiber(v),
  x = (W_v -> E.D -> X)(z),
  q = alpha(z) in Spec(T_v),
  T_v = Γ(E.D,⊤) ⊗[O_K] κ(v).

The source-local arithmetic length is weighted by log #κ(X,x),
whereas the finite-fibre Artinian calculation naturally uses
#κ(T_v,q). We cannot simply assert the residue extension is
degree one over the BASE κ(v). Instead we prove exactly that
κ(X,x) ≅ κ(W_v,z) ≅ κ(T_v,q).

First, a surjective map of local stalks induces a surjective
map on residue fields. This is derived explicitly using the
surjectivity of the residue quotient. Second, the ORIGINAL
meeting immersion W_v -> X is a closed immersion: its two
factors W_v -> E.D and E.ι -> X were already proved to be
closed immersions. Thus it induces a bijection of residue fields,
not just an injection.

Finally the canonical original W_v ≅ Spec T_v and Mathlib's
Spec.stalkIso identify the second residue field with the
residue quotient of Localization.AtPrime q.

The resulting cardinality equality is a derived theorem on the
actual source geometry. No residue degree one over κ(v), or
numerical intersection identity, is passed as a hypothesis.

SOURCE DRAFT — pinned Lean compilation and kernel checks pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

/-- Surjectivity of a genuine morphism on local rings implies
SURJECTIVITY of its induced residue field map. Injectivity of
the latter is automatic because its source is a field. -/
theorem originalResidueFieldMap_surjective_of_stalkMap_surjective
    {X Y : Scheme} (f : X ⟶ Y) (z : X)
    (h : Function.Surjective (f.stalkMap z).hom) :
    Function.Surjective (f.residueFieldMap z).hom := by
  intro b
  obtain ⟨b₀, rfl⟩ :=
    (IsLocalRing.residue_surjective
      (R := X.presheaf.stalk z)) b
  obtain ⟨a, ha⟩ := h b₀
  refine ⟨IsLocalRing.residue (Y.presheaf.stalk (f z)) a, ?_⟩
  change (IsLocalRing.ResidueField.map (f.stalkMap z).hom)
    (IsLocalRing.residue (Y.presheaf.stalk (f z)) a) =
      IsLocalRing.residue (X.presheaf.stalk z) b₀
  rw [IsLocalRing.ResidueField.map_residue, ha]

variable {K : Type*} [Field K] [NumberField K]

/-- The ACTUAL map W_v -> X, not just W_v -> E.D,
is a closed immersion at each nonzero base prime. This
is the composite of TWO ORIGINAL closed immersions. -/
theorem originalHorizontalVerticalMeetingImmersion_isClosedImmersion
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsClosedImmersion
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v)) := by
  letI : IsClosedImmersion
      ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)) :=
    originalHorizontalVerticalMeetingToHorizontal_isClosedImmersion C E v
  change IsClosedImmersion
    ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) ≫ E.ι)
  infer_instance

/-- Canonical isomorphism of residue fields of the original
surface intersection x and the original meeting fibre W_v.
This is **not** a claim that κ(x)=κ(v); it preserves the
possibly nontrivial extension degree over the base place. -/
noncomputable def originalHorizontalVertical_surfaceResidueEquivMeeting
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    C.X.residueField
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z) ≃+*
    (originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)).residueField z := by
  let j := originalHorizontalVerticalMeetingImmersion C E
    (originalFiniteBasePrime v)
  letI : IsClosedImmersion j :=
    originalHorizontalVerticalMeetingImmersion_isClosedImmersion C E v
  have hs : Function.Surjective (j.stalkMap z).hom :=
    j.stalkMap_surjective z
  refine RingEquiv.ofBijective (j.residueFieldMap z).hom ?_
  exact ⟨(j.residueFieldMap z).hom.injective,
    originalResidueFieldMap_surjective_of_stalkMap_surjective
      j z hs⟩

/-- The ACTUAL surface closed point's residue field is canonically
isomorphic to the residue field of its corresponding original
finite-fibre affine localization T_v,q. This is the necessary
bridge for weighted arithmetic intersection sums. -/
noncomputable def originalHorizontalVertical_surfaceResidueEquivFibreTensorLocal
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    let T := Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)
    let q : PrimeSpectrum T :=
      (originalHorizontal_fibreTensorSpecIso C E
        (originalFiniteBasePrime v)).hom z
    C.X.residueField
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z) ≃+*
      IsLocalRing.ResidueField
        (Localization.AtPrime q.asIdeal) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  let vp := originalFiniteBasePrime v
  let T := Γ(E.D, ⊤) ⊗[𝓞 K]
    (Spec (CommRingCat.of (𝓞 K))).residueField vp
  let W := originalHorizontalVerticalMeetingScheme C E vp
  let α := originalHorizontal_fibreTensorSpecIso C E vp
  let q : Spec (CommRingCat.of T) := α.hom z
  haveI : IsIso (α.hom.stalkMap z) := inferInstance
  let eW : W.presheaf.stalk z ≃+*
      (Spec (CommRingCat.of T)).presheaf.stalk q :=
    (asIso (α.hom.stalkMap z)).commRingCatIsoToRingEquiv.symm
  let eSpec : (Spec (CommRingCat.of T)).presheaf.stalk q ≃+*
      Localization.AtPrime q.asIdeal :=
    (Spec.stalkIso (CommRingCat.of T) q).commRingCatIsoToRingEquiv
  exact (originalHorizontalVertical_surfaceResidueEquivMeeting
    C E v z).trans
      (IsLocalRing.ResidueField.mapEquiv (eW.trans eSpec))

/-- ORIGINAL surface residue weight equals the real finite fibre
local factor's residue weight. It retains the full nontrivial
degree [κ(x):κ(v)] when present. -/
theorem originalHorizontalVertical_surfaceResidueCard_eq_fibreTensorLocal
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    let T := Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)
    let q : PrimeSpectrum T :=
      (originalHorizontal_fibreTensorSpecIso C E
        (originalFiniteBasePrime v)).hom z
    surfacePointResidueCard C.X
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z) =
      Nat.card (IsLocalRing.ResidueField
        (Localization.AtPrime q.asIdeal)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  change Nat.card
    (C.X.residueField
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z)) =
    Nat.card (IsLocalRing.ResidueField
      (Localization.AtPrime
        ((originalHorizontal_fibreTensorSpecIso C E
          (originalFiniteBasePrime v)).hom z).asIdeal))
  exact Nat.card_congr
    (originalHorizontalVertical_surfaceResidueEquivFibreTensorLocal
      C E v z).toEquiv

end ArithCoh.Faltings.Calculus
