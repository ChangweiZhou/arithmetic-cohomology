module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry
public import RequestProject.ClosedImmersion.PushforwardSections

/-!
# Pinned original vertical-component residue map and scalar factorization

This module isolates the *correctly typed* scalar factorization
O_K -> k(v) -> Gamma(C_v) from the heavy vertical insertion /
supported cohomology chain. The field k(v), morphisms and
Gamma(Spec k(v)) comparison are the ORIGINAL geometric ones.

The earlier mistaken direct composition of two `baseHom` maps
was ill-typed and is NOT reintroduced here.

This light import is reusable in finite-field RR on EVERY
line sheaf of C_v, without pulling in 30+ uncompiled Cartier
insertion and determinant modules.

Source-level refactor; compiler/kernel not run.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.ClosedImmersion

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The EXACT original number-ring-to-residue-field scalar map, with
the pinned Gamma(Spec k) ≅ k normalization made explicit. This corrects
the otherwise ill-typed composition of two unrelated baseHom maps:
baseHom of the field morphism has domain k, while baseHom of the
residue-section morphism lands in Gamma(Spec k), not directly k. -/
noncomputable def originalVerticalComponent_baseResidueRingHom
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (𝓞 K) →+*
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v) :=
  (Scheme.ΓSpecIso
      (CommRingCat.of ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)))).hom.hom.comp
    (baseHom ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
      (originalFiniteBasePrime v)))

/-- The original vertical component's base action factors through
the ACTUAL finite residue field k(v), via a correctly typed map
O_K → k(v) → Γ(C_v,O). Both the factorization and its algebra
maps are the existing original geometric morphisms, not chosen
ring maps. -/
theorem originalVerticalComponent_baseHom_factorsFiniteResidue
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    baseHom (originalVerticalComponentImmersion C x v hx ≫ C.f) =
      (baseHom (originalVerticalComponentToResidueField C x v hx)).comp
        (originalVerticalComponent_baseResidueRingHom v) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
  let p := originalVerticalComponentToResidueField C x v hx
  let g := (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
      (originalFiniteBasePrime v)
  rw [originalVerticalComponent_overBase C x v hx]
  rw [ArithCoh.ClosedImmersion.baseHom_comp p g]
  apply RingHom.ext
  intro r
  change p.appTop.hom ((baseHom g) r) =
    p.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
          ((baseHom g) r)))
  exact congrArg p.appTop.hom
    ((Iso.inv_hom_id_apply (C := CommRingCat)
      (Scheme.ΓSpecIso (CommRingCat.of k)) ((baseHom g) r)).symm)

/-- The coefficient field through which the ORIGINAL vertical
component's actual scalar action factors is FINITE, via the
previously proved arithmetic-number-field residue equivalence. -/
theorem originalVerticalComponent_coefficientFieldFinite
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite ((Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)) :=
  originalFinitePrime_schemeResidueFinite v

end ArithCoh.Faltings.Calculus
