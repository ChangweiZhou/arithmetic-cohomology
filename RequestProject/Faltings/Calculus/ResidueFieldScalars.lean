module

public import RequestProject.Faltings.Calculus.ComponentCohomologyTransport
public import RequestProject.SerreLambda.TwoAffineAmplitude
public import RequestProject.SerreLambda.TwoAffineCurveCover
public import RequestProject.ClosedImmersion.LineBundleCoherence
public import RequestProject.BaseLinear.SchemeAction

/-!
# Faltings 1984 §4, work package item 2: residue-field scalars

Discharges the `FibreCohomologyFiniteness` interface from
`ComponentCohomologyTransport.lean` as far as the branch supports,
**reusing** checked infrastructure — nothing rebuilt.

## What is proved here

- **Scalar tower** (`residueFieldAction`, `residueReductionMap`,
  `residueScalar_compat`): the residue field `κ(v)` at the finite base
  prime acts on the fibre's global sections via the fibre's structure map
  `X_v → Spec κ(v)` (`Scheme.Hom.fiberToSpecResidueField`); the reduction
  map `𝓞 K → κ(v)` comes from the residue-field point
  `Spec κ(v) → Spec 𝓞 K` (`fromSpecResidueField`) via global sections.
  Compatibility (`resAction.comp resMap = baseHom (j_v ≫ C.f)`) is PROVED
  from the pullback square defining the scheme-theoretic fibre plus the
  functoriality of `baseHom` (`baseHom_comp`).
- **Vanishing above degree 1** (`fibre_H2plus_vanish`): for every line
  bundle on the vertical fibre (with atlas), `H^q = 0` for `q ≥ 2` with
  the residue-field scalars. Reuses
  `ArithCoh.SerreLambda.twoAffineCover_HR_subsingleton` (two-affine-cover
  amplitude), `ArithCoh.ClosedImmersion.lineBundle_isQuasicoherent`, and
  `ArithCoh.SerreLambda.projectiveCurve_fiber_twoAffineCover`; the
  separatedness of the fibre is derived from properness exactly as in
  `FibreCohomologyVanishing.lean`.
- **Assembly** (`fibreCohomologyFiniteness`): builds
  `FibreCohomologyFiniteness` from the single remaining named hypothesis.

## What remains hypothesized (explicit, named)

- `FibreH01FinitenessHyp`: finite-dimensionality of `H^0` and `H^1` over
  `κ(v)` for line-bundle inputs. This is Grothendieck's finiteness for
  proper morphisms (coherent higher direct images); it is not formalized
  anywhere on the branch. It is stated over the actual residue field
  `κ(v)` (not base-changed), so the constants-field degree is retained.
-/

@[expose] public section

noncomputable section

set_option synthInstance.maxHeartbeats 5000

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.ClosedImmersion ArithCoh.Projective
open ArithCoh.SerreLambda
open NumberField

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

/-- The residue field `κ(v)` at the finite base prime, as a genuine field
type: the scheme residue field at `verticalFibreBasePrime v`. -/
noncomputable abbrev kappaV (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Type :=
  ((Spec (CommRingCat.of (𝓞 K))).residueField (verticalFibreBasePrime v) : Type)

instance kappaV_field (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Field (kappaV v) := inferInstance

/-- The residue-field action on the fibre's global sections, from the
fibre's structure map `X_v → Spec κ(v)`. This is the `resAction` field of
`FibreCohomologyFiniteness`. -/
noncomputable def residueFieldAction (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    kappaV v →+* Γ(C.f.fiber (verticalFibreBasePrime v), ⊤) :=
  baseHom (C.f.fiberToSpecResidueField (verticalFibreBasePrime v))

/-- The `Γ(Spec R, ⊤) →+* R` RingHom from `ΓSpecIso`. -/
noncomputable def gammaSpecHom (R : CommRingCat.{u}) : Γ(Spec R, ⊤) →+* R :=
  CommRingCat.Hom.hom (Scheme.ΓSpecIso R).hom

/-- The reduction map `𝓞 K → κ(v)`, from the residue-field point
`Spec κ(v) → Spec 𝓞 K` via global sections. This is the `resMap` field. -/
noncomputable def residueReductionMap (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    𝓞 K →+* kappaV v :=
  (gammaSpecHom ((Spec (CommRingCat.of (𝓞 K))).residueField (verticalFibreBasePrime v))).comp
    (baseHom ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
      (verticalFibreBasePrime v)))

/-- Functoriality of `baseHom` for a composite of affine-base structure
maps: `baseHom (g ≫ h)` factors through the global sections of the
intermediate `Spec`. -/
theorem baseHom_comp {X : Scheme} {R S : Type} [CommRing R] [CommRing S]
    (g : X ⟶ Spec (CommRingCat.of R)) (h : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) :
    baseHom (g ≫ h)
      = (baseHom g).comp ((gammaSpecHom (CommRingCat.of R)).comp (baseHom h)) := by
  unfold baseHom gammaSpecHom
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  simp only [RingHom.comp_assoc]
  congr 1
  have hid : (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv)).comp
      (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).hom))
      = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.hom_inv_id]
    rfl
  rw [← RingHom.comp_assoc, hid, RingHom.id_comp]

/-- Scalar-tower compatibility: the `κ(v)`-action extends the transported
`𝓞 K`-action. PROVED from the pullback square defining the
scheme-theoretic fibre (`pullback.condition`) and `baseHom_comp`. -/
theorem residueScalar_compat (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (residueFieldAction C v).comp (residueReductionMap v)
      = baseHom ((verticalFibreImmersion C v) ≫ C.f) := by
  have hsq : (verticalFibreImmersion C v) ≫ C.f
      = C.f.fiberToSpecResidueField (verticalFibreBasePrime v) ≫
        (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField (verticalFibreBasePrime v) :=
    pullback.condition
  rw [hsq, baseHom_comp]
  rfl

/-- Vanishing above degree 1 on the vertical fibre with residue-field
scalars: for every line bundle (with atlas), `H^q = 0` for `q ≥ 2`.
PROVED by reusing the two-affine-cover amplitude
(`twoAffineCover_HR_subsingleton`); the fibre's separatedness is derived
from properness as in `FibreCohomologyVanishing.lean`. -/
theorem fibre_H2plus_vanish (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (M : (C.f.fiber (verticalFibreBasePrime v)).Modules)
    {𝔘 : FiniteAffineCover (C.f.fiber (verticalFibreBasePrime v))}
    (A : LineBundleAtlas M 𝔘) (q : ℕ) (hq : 2 ≤ q) :
    ∀ x : HR (residueFieldAction C v) M q, x = 0 := by
  haveI : IsProper C.f := C.proper
  haveI : IsProper (C.f.fiberToSpecResidueField (verticalFibreBasePrime v)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  haveI : (C.f.fiber (verticalFibreBasePrime v)).IsSeparated := by
    constructor
    rw [← terminal.comp_from (C.f.fiberToSpecResidueField (verticalFibreBasePrime v))]
    infer_instance
  haveI := lineBundle_isQuasicoherent A
  obtain ⟨U, V, hU, hV, hcov⟩ :=
    projectiveCurve_fiber_twoAffineCover C (verticalFibreBasePrime v)
  have hss := twoAffineCover_HR_subsingleton (F := M)
    (residueFieldAction C v) hU hV hcov q hq
  exact fun x => Subsingleton.elim x 0

/-- The exact proper-finiteness input still missing from the branch:
finite-dimensionality of `H^0` and `H^1` over the actual residue field
`κ(v)` for line-bundle inputs on the vertical fibre. This is
Grothendieck's finiteness for proper morphisms; it is not formalized
anywhere on the branch. Stated over `κ(v)` itself (not base-changed), so
the constants-field degree is retained. -/
def FibreH01FinitenessHyp (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (M : (C.f.fiber (verticalFibreBasePrime v)).Modules)
    {𝔘 : FiniteAffineCover (C.f.fiber (verticalFibreBasePrime v))}
    (_ : LineBundleAtlas M 𝔘) (q : ℕ), q ≤ 1 →
    FiniteDimensional (kappaV v) (HR (residueFieldAction C v) M q)

/-- Discharging `FibreCohomologyFiniteness`: the scalar tower
(`resAction`, `resMap`, `compat`) and the `q ≥ 2` vanishing are proved
above; only the `H^0`/`H^1` finite-dimensionality remains, as the
explicit named hypothesis `FibreH01FinitenessHyp`. -/
noncomputable def fibreCohomologyFiniteness (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (h01 : FibreH01FinitenessHyp C v) :
    FibreCohomologyFiniteness C v (kappaV v) where
  resAction := residueFieldAction C v
  resMap := residueReductionMap v
  compat := residueScalar_compat C v
  H01_finite := h01
  H2plus_vanish := fibre_H2plus_vanish C v

end ArithCoh.Faltings.Calculus
