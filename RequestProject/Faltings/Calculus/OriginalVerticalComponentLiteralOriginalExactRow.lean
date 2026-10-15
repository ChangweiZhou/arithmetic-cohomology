module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentNormalizedRestrictionUnit
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentInsertionIdentified

/-!
# The literal original vertical restriction row, with IDENTICAL maps

The existing short exact row uses the native ideal-defined subscheme
j=(i.ker).subschemeι, which is canonically isomorphic over X to the
original component i : C_v ⟶ X. The preceding normalized supported
comparison produces an iso Q_j ≅ Q_i satisfying the EXACT map equality
η_j(M) ≫ comparison = η_i(M).

This file transports the exact row's final term along THAT exact
normalization. Consequently the row now has the literal original
restriction quotient i_* i^*N(C_v), not the native surrogate:

   0 → N → N(C_v) → i_* i^*N(C_v) → 0.

The first arrow is the original ideal-normalized canonical insertion
by the earlier explicit tensor pure-section theorem; the second is
literally the restriction-unit η_i of Faltings' original component.

No H¹=0 hypothesis, finite-flat horizontal divisor, or unrelated
Cartier frame is introduced. This is the last geometric exact-row
identification needed before the finite-residue-field and arithmetic
metric comparisons. Uncompiled source candidate only.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The original vertical positive line M together with the literal
original component immersion i, not its auxiliary ideal-defined image. -/
noncomputable def originalRegularModel_verticalLiteralOriginalExactRow
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ShortComplex C.X.Modules := by
  let S := originalRegularModel_verticalOriginalExactRow
    C hregular hdim x v hx N hN
  let E := (originalRegularModel_verticalNormalizedSupportedIso
    C hregular hdim x v hx N hN).val
  exact ShortComplex.mk S.f (S.g ≫ E.hom) (by
    rw [← Category.assoc, S.zero, zero_comp])

/-- Explicit original short-exact-row iso; left two terms are
identity, while the supported quotient uses the UNIQUE
restriction-unit-normalized comparison. -/
noncomputable def originalRegularModel_verticalLiteralOriginalExactRowIso
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalRegularModel_verticalOriginalExactRow
      C hregular hdim x v hx N hN ≅
    originalRegularModel_verticalLiteralOriginalExactRow
      C hregular hdim x v hx N hN := by
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let i := originalVerticalComponentImmersion C x v hx
  let S := originalRegularModel_verticalOriginalExactRow
    C hregular hdim x v hx N hN
  let E := (originalRegularModel_verticalNormalizedSupportedIso
    C hregular hdim x v hx N hN).val
  refine ShortComplex.isoMk (Iso.refl N) (Iso.refl M) E ?_ ?_
  · simp [originalRegularModel_verticalLiteralOriginalExactRow, S, E]
  · simp [originalRegularModel_verticalLiteralOriginalExactRow, S, E]

/-- The actual literal original component row is SHORT EXACT,
with H¹(C_v,...) retained and without any supplied exactness
or finite-flat horizontal assumption. -/
theorem originalRegularModel_verticalLiteralOriginalExactRow_shortExact
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalRegularModel_verticalLiteralOriginalExactRow
      C hregular hdim x v hx N hN).ShortExact :=
  ShortComplex.shortExact_of_iso
    (originalRegularModel_verticalLiteralOriginalExactRowIso
      C hregular hdim x v hx N hN)
    (originalRegularModel_verticalOriginalExactRow_shortExact
      C hregular hdim x v hx N hN)

/-- The first arrow of the literal original short exact row is
the previously derived IDEAL-normalized canonical inclusion,
not a substitute morphism chosen after taking a cokernel. -/
theorem originalRegularModel_verticalLiteralOriginalExactRow_f
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalRegularModel_verticalLiteralOriginalExactRow
      C hregular hdim x v hx N hN).f =
    originalRegularModel_verticalCanonicalInsertion
      C hregular hdim x v hx N hN := by
  exact originalRegularModel_verticalOriginalExactRow_f_eq_canonical
    C hregular hdim x v hx N hN

/-- The second arrow is LITERALLY the original component's
canonical pullback/pushforward restriction unit, not merely
some quotient map with an isomorphic target. -/
theorem originalRegularModel_verticalLiteralOriginalExactRow_g
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let i := originalVerticalComponentImmersion C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    (originalRegularModel_verticalLiteralOriginalExactRow
      C hregular hdim x v hx N hN).g =
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M := by
  let e := originalRegularModel_verticalNormalizedSupportedIso
    C hregular hdim x v hx N hN
  change (Scheme.Modules.pullbackPushforwardAdjunction
      ((originalVerticalComponentImmersion C x v hx).ker.subschemeι)).unit.app
        (originalRegularModel_verticalPositiveTwist
          C hregular hdim x v hx N hN) ≫ e.val.hom =
      (Scheme.Modules.pullbackPushforwardAdjunction
        (originalVerticalComponentImmersion C x v hx)).unit.app
          (originalRegularModel_verticalPositiveTwist
            C hregular hdim x v hx N hN)
  exact e.property

end ArithCoh.Faltings.Calculus
