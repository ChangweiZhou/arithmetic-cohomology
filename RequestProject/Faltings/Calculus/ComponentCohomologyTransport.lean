module

public import RequestProject.ClosedImmersion.DerivedTransport
public import RequestProject.ClosedImmersion.ProjectiveLinePushforwardCore
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Faltings 1984 §4, work package item 1: component cohomology via closed-immersion transport

Transports cohomology through the actual fibre-component closed immersion by
**reusing** the checked DRR closed-immersion comparison — nothing is rebuilt.

## Reused (proved) material

- `ArithCoh.ClosedImmersion.closedImmersion_sheafH_equiv`:
  `(modAb (pushforward i M)).H' q ⊤ ≃+ (modAb M).H' q ⊤` for a closed
  immersion `i : S ⟶ T`, all degrees `q`
  (`RequestProject/ClosedImmersion/DerivedTransport.lean`).
- `ArithCoh.ClosedImmersion.closedImmersion_sheafH_linearEquiv`:
  the same equivalence as `R`-linear maps for the canonical structure-ring
  actions.
- `ArithCoh.ClosedImmersion.closedImmersion_sheafH_over_linearEquiv`:
  the over-a-base version.
- `ArithCoh.ClosedImmersion.projective_pushforward_isFinitePresentation`:
  for a closed immersion into projective space over a Noetherian ring, the
  pushforward of a line bundle (with atlas) is finitely presented
  (`RequestProject/ClosedImmersion/ProjectivePushforward.lean`).
- `ArithCoh.Faltings.Calculus.verticalFibreImmersion_isClosedImmersion`:
  the actual closed immersion `C.f.fiberι (verticalFibreBasePrime v)`,
  i.e. the scheme-theoretic vertical fibre `X_v ⟶ X` over a finite base
  prime `v`. The argument follows
  `ForwardVerticalFibreIdealSupport.lean` (`originalVerticalFibre_isClosedImmersion`),
  but is proved locally from Mathlib: that Forward file is an unverified
  draft ("SOURCE DRAFT ONLY") whose elaboration is pathologically slow
  (70+ minutes for 179 lines), so depending on it is not viable; the
  20-line closed-immersion chain below is the same mathematics.

## Scope note

The concrete closed immersion available on the Faltings side is the **full**
vertical fibre `X_v ⟶ X`. Individual irreducible components of `X_v` are
not yet identified as closed immersions on the Faltings side (see the
docstring of `ForwardVerticalFibreIdealSupport.lean`: identifying them "remains
a separate §2 task"). Every transport below is stated for the fibre immersion
`j_v`; it applies verbatim to any irreducible component once a closed
immersion for it is supplied.

## Finiteness record

- PROVED here (`verticalFibre_pushforward_isFinitePresentation`): applying
  `projective_pushforward_isFinitePresentation` to the composite closed
  immersion `j_v ≫ C.embedding`, the pushforward of a line bundle on `X_v`
  to projective space is finitely presented. Via `fibrePushforwardComp`
  this is `(C.embedding)_* ((j_v)_* M)`.
- EXPLICIT HYPOTHESIS (`FibreCohomologyFiniteness`): the residue-field
  scalar tower `𝓞 K → κ(v) → Γ(X_v, ⊤)` and finite-dimensionality of
  `H^0`, `H^1` over `κ(v)`. This is work-package item 2's input; it is
  recorded, not proved.
-/

@[expose] public section

noncomputable section

set_option synthInstance.maxHeartbeats 5000

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.ClosedImmersion ArithCoh.Projective
open NumberField

-- Sheafify instances for actual sheaf cohomology, mirroring
-- `RequestProject/ClosedImmersion/ProjectivePushforward.lean`.
local instance (X : Scheme.{u}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) (U : X.Opens) :
    HasSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := (_root_.Opens.grothendieckTopology X).over U) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K)
variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-- Finite base prime as a point of `Spec (𝓞 K)`, from the genuine nonzero
prime ideal in Mathlib's Dedekind-domain height-one spectrum. -/
noncomputable def verticalFibreBasePrime :
    Spec (CommRingCat.of (𝓞 K)) :=
  ⟨v.asIdeal, v.isPrime⟩

/-- A nonzero number-field base prime is a closed point of `Spec (𝓞 K)`. -/
theorem verticalFibreBasePrime_isClosed :
    IsClosed ({verticalFibreBasePrime v} :
      Set (Spec (CommRingCat.of (𝓞 K)))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal
    (verticalFibreBasePrime v)).mpr v.isMaximal

/-- Its residue-field point immersion is a closed immersion. -/
theorem verticalFibreBasePrime_isClosedImmersion :
    IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (verticalFibreBasePrime v)) :=
  (isClosed_singleton_iff_isClosedImmersion).mp
    (verticalFibreBasePrime_isClosed v)

/-- The true fibre inclusion `X_v ⟶ X` is a closed immersion, by stable
base change of the closed residue-field point. `fiberι` is definitionally
`pullback.fst`, so the Mathlib base-change instance applies. -/
theorem verticalFibreImmersion_isClosedImmersion_aux :
    IsClosedImmersion (C.f.fiberι (verticalFibreBasePrime v)) := by
  haveI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (verticalFibreBasePrime v)) :=
    verticalFibreBasePrime_isClosedImmersion v
  change IsClosedImmersion
    (CategoryTheory.Limits.pullback.fst C.f
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (verticalFibreBasePrime v)))
  infer_instance

/-- The actual vertical fibre closed immersion `j_v : X_v ⟶ X` over the
finite base prime `v`. -/
noncomputable abbrev verticalFibreImmersion :
    C.f.fiber (verticalFibreBasePrime v) ⟶ C.X :=
  C.f.fiberι (verticalFibreBasePrime v)

/-- The fibre immersion is a closed immersion (instance for rewriting). -/
instance verticalFibre_isClosedImmersion :
    IsClosedImmersion (verticalFibreImmersion C v) :=
  verticalFibreImmersion_isClosedImmersion_aux C v

/-- CI4 for the vertical fibre, Faltings-side name: cohomology of the
pushforward on `X` agrees with cohomology on the fibre `X_v`, in every
degree `q`. Reuses `ArithCoh.ClosedImmersion.closedImmersion_sheafH_equiv`. -/
noncomputable def verticalFibre_sheafH_addEquiv
    (M : (C.f.fiber (verticalFibreBasePrime v)).Modules) (q : ℕ) :
    (modAb (pushforward (verticalFibreImmersion C v) M)).H' q ⊤ ≃+
      (modAb M).H' q ⊤ :=
  closedImmersion_sheafH_equiv (verticalFibreImmersion C v) M q

/-- Scalar-action compatibility: the fibre transport is `R`-linear for the
canonical structure-ring actions on both sides. Reuses
`ArithCoh.ClosedImmersion.closedImmersion_sheafH_linearEquiv`; the stated
type is inferred from it (it is the `R`-linear refinement of
`verticalFibre_sheafH_addEquiv`). -/
noncomputable def verticalFibre_sheafH_linearEquiv
    {R : Type} [CommRing R]
    (M : (C.f.fiber (verticalFibreBasePrime v)).Modules) (q : ℕ)
    (φ : R →+* Γ(C.X, ⊤)) :=
  closedImmersion_sheafH_linearEquiv (verticalFibreImmersion C v) M q φ

/-- `𝓞 K`-linear transport in the arithmetic setting: pushforward cohomology
with the base structure-map action corresponds to fibre cohomology with the
pulled-back action. Reuses
`ArithCoh.ClosedImmersion.closedImmersion_sheafH_over_linearEquiv`. -/
noncomputable def verticalFibre_sheafH_overOK_linearEquiv
    (M : (C.f.fiber (verticalFibreBasePrime v)).Modules) (q : ℕ) :
    HR (baseHom C.f) (pushforward (verticalFibreImmersion C v) M) q ≃ₗ[𝓞 K]
      HR (baseHom ((verticalFibreImmersion C v) ≫ C.f)) M q :=
  closedImmersion_sheafH_over_linearEquiv (verticalFibreImmersion C v) M q
    ((verticalFibreImmersion C v) ≫ C.f) C.f rfl

/-- The projective pushforward factors through the fibre pushforward:
`(j_v ≫ C.embedding)_* M ≅ (C.embedding)_* ((j_v)_* M)`. This connects the
finiteness below (on projective space) with the transport above (on `X`). -/
noncomputable def fibrePushforwardComp
    (M : (C.f.fiber (verticalFibreBasePrime v)).Modules) :
    (Scheme.Modules.pushforward
      ((verticalFibreImmersion C v) ≫ C.embedding)).obj M ≅
      (Scheme.Modules.pushforward C.embedding).obj
        ((Scheme.Modules.pushforward (verticalFibreImmersion C v)).obj M) :=
  (Scheme.Modules.pushforwardComp (verticalFibreImmersion C v) C.embedding).app M

/-- The checked projective finiteness theorem applied to the actual fibre:
for the composite closed immersion `j_v ≫ C.embedding` into projective
space, the pushforward of a line bundle on `X_v` (with atlas) is finitely
presented. Reuses
`ArithCoh.ClosedImmersion.projective_pushforward_isFinitePresentation`.

The separatedness of the fibre is taken as an explicit hypothesis: it is
the standard fact that a closed subscheme of the separated scheme `C.X`
is separated, not yet instantiated as an instance on the branch. -/
theorem verticalFibre_pushforward_isFinitePresentation
    [(C.f.fiber (verticalFibreBasePrime v)).IsSeparated]
    (M : (C.f.fiber (verticalFibreBasePrime v)).Modules)
    {𝔘 : FiniteAffineCover (C.f.fiber (verticalFibreBasePrime v))}
    (A : LineBundleAtlas M 𝔘) :
    SheafOfModules.IsFinitePresentation
      ((Scheme.Modules.pushforward
        ((verticalFibreImmersion C v) ≫ C.embedding)).obj M) := by
  haveI := C.closed
  exact projective_pushforward_isFinitePresentation
    ((verticalFibreImmersion C v) ≫ C.embedding) M A

/-- Explicit hypothesis recording the exact finiteness input still needed
beyond the checked projective finite-presentation theorem (work-package
item 2's input).

`verticalFibre_pushforward_isFinitePresentation` gives finite presentation
of the projective-space pushforward, and `verticalFibre_sheafH_*` gives the
`𝓞 K`-linear cohomology comparison. What is NOT on the branch:
(i) the residue-field scalar tower `𝓞 K → κ(v) → Γ(X_v, ⊤)`,
(ii) finite-dimensionality of `H^0(X_v, M)` and `H^1(X_v, M)` over `κ(v)`
for line-bundle inputs,
(iii) vanishing for `q ≥ 2`.
The `compat` field pins the scalar tower: the `κ(v)`-action extends the
`𝓞 K`-action transported above. -/
structure FibreCohomologyFiniteness
    (κv : Type) [Field κv] where
  /-- The residue-field action on the fibre's global sections. -/
  resAction : κv →+* Γ(C.f.fiber (verticalFibreBasePrime v), ⊤)
  /-- The reduction map from the base ring. -/
  resMap : 𝓞 K →+* κv
  /-- Scalar-tower compatibility: the `κ(v)`-action extends the transported
  `𝓞 K`-action. -/
  compat : resAction.comp resMap
    = baseHom ((verticalFibreImmersion C v) ≫ C.f)
  /-- `H^0` and `H^1` are finite-dimensional over `κ(v)` for line-bundle
  inputs. -/
  H01_finite : ∀ (M : (C.f.fiber (verticalFibreBasePrime v)).Modules)
    {𝔘 : FiniteAffineCover (C.f.fiber (verticalFibreBasePrime v))}
    (_ : LineBundleAtlas M 𝔘) (q : ℕ), q ≤ 1 →
    FiniteDimensional κv (HR resAction M q)
  /-- No cohomology above degree 1 on the (1-dimensional) fibre. -/
  H2plus_vanish : ∀ (M : (C.f.fiber (verticalFibreBasePrime v)).Modules)
    {𝔘 : FiniteAffineCover (C.f.fiber (verticalFibreBasePrime v))}
    (_ : LineBundleAtlas M 𝔘) (q : ℕ), 2 ≤ q →
    ∀ x : HR resAction M q, x = 0

end ArithCoh.Faltings.Calculus
