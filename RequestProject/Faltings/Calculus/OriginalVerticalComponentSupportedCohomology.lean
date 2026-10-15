module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentOriginalExactRow
public import RequestProject.ClosedImmersion.ModuleCohomologyNaturality
public import RequestProject.Faltings.Calculus.OriginalFinitePlaceResidueFields

/-!
# Actual original vertical-component supported cohomology, including H¹

Let i : C_v ⟶ X be the LITERAL height-one component closed immersion
built in OriginalVerticalComponentGeometry, and let
i⁎ N be a genuine pullback module sheaf on the actual C_v.

The existing closed-immersion cohomology theorem is all-degree AND
linear for the original base structure map. We apply it to this exact
i rather than a generic substitute or a finite-flat horizontal divisor:
  H^q(X, i_* i^* N) ≃ H^q(C_v, i^* N)
over O_K for EVERY q, in particular BOTH q=0 and q=1.

No claim that H¹(C_v,i^*N) vanishes, nor that it is already finite
as an O_K-module, is made by these equivalences. The same theorem
is available on the native ideal-subsheme j of the earlier exact
row; the remaining task is to compare those two supported sheaves
and their restriction-unit maps through the canonical over-X iso.

The actual C_v → Spec k(v) projection and known finite residue field
are retained. Source only: no Lean/Lake/kernel/CI acceptance.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.ClosedImmersion ArithCoh.SheafCoh
open ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- ALL-degree original-component sheaf-cohomology comparison,
O_K-linear for the ACTUAL structure map C_v → X → Spec O_K. -/
noncomputable def originalVerticalComponent_supportedH_linearEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (M : (originalVerticalComponentScheme C x v hx).Modules)
    (q : ℕ) :
    let i := originalVerticalComponentImmersion C x v hx
    HR (baseHom C.f) (ArithCoh.ClosedImmersion.pushforward i M) q ≃ₗ[𝓞 K]
      HR (baseHom (i ≫ C.f)) M q := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i :=
    originalVerticalComponent_isClosedImmersion C x v hx
  exact closedImmersion_sheafH_overBase_linearEquiv i M q C.f

/-- q=0: actual supported global sections = original C_v global
sections, retaining the exact O_K scalar action. -/
noncomputable def originalVerticalComponent_supportedH0_linearEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (M : (originalVerticalComponentScheme C x v hx).Modules) :
    let i := originalVerticalComponentImmersion C x v hx
    HR (baseHom C.f) (ArithCoh.ClosedImmersion.pushforward i M) 0 ≃ₗ[𝓞 K]
      HR (baseHom (i ≫ C.f)) M 0 :=
  originalVerticalComponent_supportedH_linearEquiv C x v hx M 0

/-- q=1: actual supported H¹ = original proper C_v H¹; no
artificial vanishing of the vertical component H¹ is used. -/
noncomputable def originalVerticalComponent_supportedH1_linearEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (M : (originalVerticalComponentScheme C x v hx).Modules) :
    let i := originalVerticalComponentImmersion C x v hx
    HR (baseHom C.f) (ArithCoh.ClosedImmersion.pushforward i M) 1 ≃ₗ[𝓞 K]
      HR (baseHom (i ≫ C.f)) M 1 :=
  originalVerticalComponent_supportedH_linearEquiv C x v hx M 1

/-- The exact native ideal-defined component j has the same
all-degree closed-immersion transport. Its source is the actual
pullback of the positive line from the earlier exact row, not
a replacement chosen coefficient sheaf. -/
noncomputable def originalRegularModel_verticalNativeSupportedH_linearEquiv
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) (q : ℕ) :
    let I := (originalVerticalComponentImmersion C x v hx).ker
    let j := I.subschemeι
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    HR (baseHom C.f)
      (ArithCoh.DRR.Divisor.restrictQuot j M) q ≃ₗ[𝓞 K]
    HR (baseHom (j ≫ C.f))
      ((Scheme.Modules.pullback j).obj M) q := by
  let I := (originalVerticalComponentImmersion C x v hx).ker
  let j := I.subschemeι
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  letI : IsClosedImmersion j := inferInstance
  exact closedImmersion_sheafH_overBase_linearEquiv
    j ((Scheme.Modules.pullback j).obj M) q C.f

/-- The original vertical component's base action factors through
the ACTUAL finite residue field k(v), with NO chosen extension
of the coefficient ring. This is the original fibre-projection
identity, not a fresh field-structure hypothesis. -/
theorem originalVerticalComponent_baseHom_factorsFiniteResidue
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    baseHom (originalVerticalComponentImmersion C x v hx ≫ C.f) =
      (baseHom (originalVerticalComponentToResidueField C x v hx)).comp
        (baseHom ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
          (originalFiniteBasePrime v))) := by
  rw [originalVerticalComponent_overBase C x v hx]
  exact ArithCoh.ClosedImmersion.baseHom_comp
    (originalVerticalComponentToResidueField C x v hx)
    ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
      (originalFiniteBasePrime v))

/-- The coefficient field through which the ORIGINAL vertical
component's actual scalar action factors is FINITE, via the
previously proved arithmetic-number-field residue equivalence. -/
theorem originalVerticalComponent_coefficientFieldFinite
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite ((Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)) :=
  originalFinitePrime_schemeResidueFinite v

end ArithCoh.Faltings.Calculus
