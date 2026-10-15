module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentNativeSubscheme
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveTwist
public import RequestProject.SerreLambda.PullbackUnitCoherence
public import RequestProject.DRR.Divisor.ClosedUnitEpi
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The literal original vertical component restriction-unit square

For a scheme isomorphism e : D ≅ J, the *genuine* module pullback-unit
F ⟶ e_* e^* F is an isomorphism. This is shown using Mathlib's
open-immersion restriction adjunction: the image of e is the whole
target, so the actual restriction unit acts by an invertible open
restriction map. The existing SerreLambda.pullbackUnit_restrict theorem
transfers this to the canonical pullback adjunction.

Given the over-X equality e.hom ≫ j = i, the existing DRR
exists_unit_factor theorem is then used WITHOUT changing its unit
normalization. It produces an isomorphism between the true supported
quotients, with the *map equality*

    η_j(M) ≫ comparison.hom = η_i(M)

on the original arithmetic surface. This is stronger than a random
isomorphism of supported sheaves: the same quotient projection and the
same original positive vertical insertion are retained.

No finite-flat-horizontal or H¹-vanishing assumptions are used.

Source candidate, NOT Lean/Lake/kernel checked.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

/-- The image of an actual scheme isomorphism, regarded as an
open immersion, is the whole target scheme. This proof constructs
the inverse-image witness from the inverse of the SAME isomorphism. -/
theorem originalIso_opensRange_eq_top
    {D J : Scheme.{0}} (e : D ≅ J) :
    e.hom.opensRange = ⊤ := by
  apply Opens.ext
  intro y
  change y ∈ Set.range (e.hom : D → J) ↔ True
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨e.inv y, ?_⟩
    have he := congrArg (fun f : J ⟶ J => f y) e.inv_hom_id
    simpa only [Scheme.Hom.comp_apply, Scheme.Hom.id_apply] using he

/-- The existing open-immersion restriction unit is an
isomorphism for a genuine scheme iso, since it restricts
every open to the same open under a surjective homeomorphism. -/
theorem originalIso_restrictAdjunction_unit_isIso
    {D J : Scheme.{0}} (e : D ≅ J) (F : J.Modules) :
    IsIso ((Scheme.Modules.restrictAdjunction e.hom).unit.app F) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro U
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  have hrev : U ≤ e.hom ''ᵁ (e.hom ⁻¹ᵁ U) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    rw [originalIso_opensRange_eq_top e]
    simp
  haveI : IsIso (homOfLE (e.hom.image_preimage_le U)) :=
    ⟨⟨homOfLE hrev, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  infer_instance

/-- The actual sheaf-module pullback/pushforward adjunction unit
along an ISO of schemes is invertible. Its normalization is
not chosen: we use the existing unique-left-adjoint comparison
from the genuine open-immersion restriction adjunction. -/
theorem originalIso_pullbackUnit_isIso
    {D J : Scheme.{0}} (e : D ≅ J) (F : J.Modules) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app F) := by
  haveI : IsIso ((Scheme.Modules.restrictAdjunction e.hom).unit.app F) :=
    originalIso_restrictAdjunction_unit_isIso e F
  rw [← ArithCoh.SerreLambda.pullbackUnit_restrict e.hom F]
  infer_instance

/-- The SAME original restriction-unit map is preserved under the
canonical over-X identification of the native ideal-defined
component with Faltings' LITERAL vertical component. The
comparison comes from composing the actual units, not from an
arbitrary abstract isomorphism of closed subschemes. -/
noncomputable def originalOverXIso_unitNormalizedSupportedIso
    {D J X : Scheme.{0}}
    (e : D ≅ J) (j : J ⟶ X) (i : D ⟶ X)
    (he : e.hom ≫ j = i) (M : X.Modules) :
    {E :
       (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj M) ≅
       (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M) //
      (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫ E.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M} := by
  obtain ⟨k,hk,hunit⟩ :=
    ArithCoh.DRR.Divisor.exists_unit_factor e.hom j i he M
  let F := (Scheme.Modules.pullback j).obj M
  haveI : IsIso
      ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app F) :=
    originalIso_pullbackUnit_isIso e F
  let β : (Scheme.Modules.pushforward j).obj F ⟶
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
    (Scheme.Modules.pushforward j).map
      ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app F) ≫ k
  haveI : IsIso k := hk
  haveI : IsIso β := by
    dsimp [β]
    infer_instance
  refine ⟨asIso β, ?_⟩
  change (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫ β =
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
  simpa only [β, Category.assoc] using hunit.symm

variable {K : Type} [Field K] [NumberField K]

/-- Restriction-unit-normalized sheaf comparison for the actual
original height-one vertical component and its own ideal-defined
subscheme, with source M=N(C_v). No independent compatibility
premise is supplied. -/
noncomputable def originalRegularModel_verticalNormalizedSupportedIso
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
    let j := i.ker.subschemeι
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    {E : ArithCoh.DRR.Divisor.restrictQuot j M ≅
         ArithCoh.DRR.Divisor.restrictQuot i M //
       (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫ E.hom =
         (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M} := by
  let i := originalVerticalComponentImmersion C x v hx
  let e := originalVerticalComponent_nativeSubschemeIso C x v hx
  exact originalOverXIso_unitNormalizedSupportedIso e i.ker.subschemeι i
    (originalVerticalComponent_nativeSubschemeIso_comp_immersion C x v hx)
    (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN)

end ArithCoh.Faltings.Calculus
