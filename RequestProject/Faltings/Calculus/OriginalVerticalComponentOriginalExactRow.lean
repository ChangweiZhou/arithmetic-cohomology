module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentNativeInsertionExact

/-!
# The original vertical N → N(C_v) is a genuine short exact sheaf row

The native scheme j : (i.ker).subscheme ⟶ X is canonically isomorphic
over X to Faltings' original vertical component i : C_v ⟶ X.
The genuine DRR restriction unit has the exact kernel sequence
  0 → twistDown(j, M) → M → j_*j^*M → 0
for M=N(C_v), with NO finite-flatness or H¹-vanishing assumption.

The already constructed original inverse-cocycle iso
  twistDown(j, N(C_v)) ≅ N
transports that exact row to
  0 → N → N(C_v) → j_*j^* N(C_v) → 0.
The source map is the actual native closed-immersion kernel arrow.
This file also constructs the literal cokernel iso of THAT source map,
and the equality of its quotient projection with the true
pullback/pushforward unit.

The equivalence between this kernel-normalized arrow and the separately
constructed tensor-inclusion-normalized arrow is the remaining map
comparison; neither is postulated to coincide.

Source only. Not Lean/Lake/kernel/CI checked.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual short complex, with first object the ORIGINAL N rather
than a separately presented kernel module, and with the actual supported
restriction sheaf as its third object. Its maps are original morphisms. -/
noncomputable def originalRegularModel_verticalOriginalExactRow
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
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let S := ArithCoh.DRR.Divisor.insertionSequence j M
  refine ShortComplex.mk
    (originalRegularModel_verticalNativeKernelInsertion
      C hregular hdim x v hx N hN)
    S.g ?_
  change ((originalRegularModel_verticalNativeNegativeTwistIso
    C hregular hdim x v hx N hN).inv ≫ S.f) ≫ S.g = 0
  rw [Category.assoc, S.zero, comp_zero]

/-- The ORIGINAL exact row is isomorphic to DRR's genuine native
closed-immersion kernel sequence by an iso of SHORT COMPLEXES.
Only its first term changes, using the previously produced
same-component tensor/negative-twist cancellation. -/
noncomputable def originalRegularModel_verticalOriginalExactRowIso
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let I := (originalVerticalComponentImmersion C x v hx).ker
    let j := I.subschemeι
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    ArithCoh.DRR.Divisor.insertionSequence j M ≅
      originalRegularModel_verticalOriginalExactRow
        C hregular hdim x v hx N hN := by
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let e := originalRegularModel_verticalNativeNegativeTwistIso
    C hregular hdim x v hx N hN
  refine ShortComplex.isoMk e (Iso.refl M)
    (Iso.refl (ArithCoh.DRR.Divisor.restrictQuot j M)) ?_ ?_
  · change e.hom ≫ (e.inv ≫ (ArithCoh.DRR.Divisor.insertionSequence j M).f) =
      (ArithCoh.DRR.Divisor.insertionSequence j M).f ≫ 𝟙 M
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
    exact (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Exactness of the source-shaped original vertical insertion row,
including the proper component's potentially nonzero H¹.
This is inherited via the exact iso above, not asserted independently. -/
theorem originalRegularModel_verticalOriginalExactRow_shortExact
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalRegularModel_verticalOriginalExactRow
      C hregular hdim x v hx N hN).ShortExact := by
  exact ShortComplex.shortExact_of_iso
    (originalRegularModel_verticalOriginalExactRowIso
      C hregular hdim x v hx N hN)
    (originalRegularModel_verticalNativeInsertion_shortExact
      C hregular hdim x v hx N hN)

/-- The cokernel of THE ORIGINAL N → N(C_v) is exactly the
supported pullback/pushforward of the actual component's
positive line. No H¹-vanishing is assumed here. -/
noncomputable def originalRegularModel_verticalOriginalCokernelIso
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let I := (originalVerticalComponentImmersion C x v hx).ker
    let j := I.subschemeι
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    cokernel (originalRegularModel_verticalOriginalExactRow
      C hregular hdim x v hx N hN).f ≅
      ArithCoh.DRR.Divisor.restrictQuot j M := by
  let S := originalRegularModel_verticalOriginalExactRow
      C hregular hdim x v hx N hN
  let hS := originalRegularModel_verticalOriginalExactRow_shortExact
    C hregular hdim x v hx N hN
  exact (cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.gIsCokernel

/-- The new original cokernel comparison preserves the LITERAL
restriction unit as quotient map, preventing an arbitrary unit or
sign scaling on the original insertion arrow. -/
theorem originalRegularModel_verticalOriginalCokernelIso_π
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let S := originalRegularModel_verticalOriginalExactRow
      C hregular hdim x v hx N hN
    cokernel.π S.f ≫
      (originalRegularModel_verticalOriginalCokernelIso
        C hregular hdim x v hx N hN).hom = S.g := by
  let S := originalRegularModel_verticalOriginalExactRow
    C hregular hdim x v hx N hN
  let hS := originalRegularModel_verticalOriginalExactRow_shortExact
    C hregular hdim x v hx N hN
  exact (cokernelIsCokernel S.f).comp_coconePointUniqueUpToIso_hom
    hS.gIsCokernel WalkingParallelPair.one

end ArithCoh.Faltings.Calculus
