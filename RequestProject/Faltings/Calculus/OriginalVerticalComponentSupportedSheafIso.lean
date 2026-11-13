module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentDeterminantClass
public import RequestProject.ClosedImmersion.RestrictionPushforward

/-!
# The supported quotient of the ORIGINAL component, not just its ideal image

Let i : D ⟶ X be the actual original vertical component immersion,
I := i.ker, j : I.subscheme ⟶ X the subscheme of that very same ideal,
and e : D ≅ I.subscheme the canonical image factorization over X.

An unnormalized isomorphism of abstract curves is not sufficient
for the original RR. Here the isomorphism is over X: e.hom ≫ j = i.

We reuse the existing pushforward-along-iso/restriction and
pullback/pushforward composition isos to produce the canonical
module-sheaf iso on the original X:
  j_* (j^* M) ≅ i_* (i^* M).

No cohomology comparison, tensor normalization or arbitrary
identification of coefficient sheaves is assumed. This is the
exact next geometric bridge from the native ideal-defined component
to Faltings' LITERAL original vertical component. Both source
and target are actual scheme module sheaves on the same X.

The remaining naturality square with the literal restriction-unit
maps η_j and η_i is separate; a sheaf iso alone does not assert it.

SOURCE CANDIDATE ONLY; not Lean/Lake/kernel/CI checked.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.ClosedImmersion

namespace ArithCoh.Faltings.Calculus

/-- The actual sheaf pushforward along a SCHEME ISOMORPHISM,
after pullback by the SAME iso, is the original coefficient
sheaf. This is built from the donor's pushforward/restriction
comparison, Mathlib pullback composition and pullback-id iso;
it introduces neither a new pushforward theory nor a
chosen inverse equivalence. -/
noncomputable def originalIso_pushforwardPullbackIso
    {D J : Scheme.{0}} (e : D ≅ J) (F : J.Modules) :
    (Scheme.Modules.pushforward e.hom).obj
      ((Scheme.Modules.pullback e.hom).obj F) ≅ F := by
  let G := (Scheme.Modules.pullback e.hom).obj F
  exact pushforwardIsoRestrict e G ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback e.inv).app G ≪≫
    (Scheme.Modules.pullbackComp e.inv e.hom).app F ≪≫
    (Scheme.Modules.pullbackCongr e.inv_hom_id).app F ≪≫
    (Scheme.Modules.pullbackId J).app F

/-- Any over-X identification of two original closed subscheme
presentations induces the actual supported-sheaf comparison,
on the SAME target surface X and the SAME coefficient M. -/
noncomputable def originalOverXIso_supportedSheafIso
    {D J X : Scheme.{0}}
    (e : D ≅ J) (j : J ⟶ X) (i : D ⟶ X)
    (he : e.hom ≫ j = i) (M : X.Modules) :
    (Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.pullback j).obj M) ≅
    (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj M) := by
  let F := (Scheme.Modules.pullback j).obj M
  let G := (Scheme.Modules.pullback e.hom).obj F
  exact (Scheme.Modules.pushforward j).mapIso
      (originalIso_pushforwardPullbackIso e F).symm ≪≫
    (Scheme.Modules.pushforwardComp e.hom j).app G ≪≫
    (Scheme.Modules.pushforwardCongr he).app G ≪≫
    (Scheme.Modules.pushforward i).mapIso
      ((Scheme.Modules.pullbackComp e.hom j).app M ≪≫
        (Scheme.Modules.pullbackCongr he).app M)

/-- Specialization to Faltings' LITERAL original vertical
height-one component and its already constructed native
ideal-defined subscheme. Both sides have the actual
coefficient M=N(C_v) and live on the original arithmetic
surface C.X. -/
noncomputable def originalRegularModel_verticalOriginalSupportedSheafIso
    {K : Type} [Field K] [NumberField K]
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
    ArithCoh.DRR.Divisor.restrictQuot j M ≅
      ArithCoh.DRR.Divisor.restrictQuot i M := by
  let i := originalVerticalComponentImmersion C x v hx
  let e := originalVerticalComponent_nativeSubschemeIso C x v hx
  exact originalOverXIso_supportedSheafIso e i.ker.subschemeι i
    (originalVerticalComponent_nativeSubschemeIso_comp_immersion C x v hx)
    (originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN)

end ArithCoh.Faltings.Calculus
