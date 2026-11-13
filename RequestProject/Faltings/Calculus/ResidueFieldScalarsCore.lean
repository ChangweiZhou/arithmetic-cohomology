module

public import RequestProject.Faltings.Calculus.ComponentCohomologyTransport
public import RequestProject.BaseLinear.SchemeActionCore

/-! Actual residue-field scalar action and reduction, with compatibility from
 the fibre pullback square. Exact declaration bodies extracted from Muse
 4c9f8113e70a4045c34dbb9aa20f12413291322b. Higher-cohomology vanishing and
 H0/H1 finiteness are separate obligations, not supplied by this source cut. -/

@[expose] public section

noncomputable section

set_option synthInstance.maxHeartbeats 5000

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.ClosedImmersion ArithCoh.Projective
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

end ArithCoh.Faltings.Calculus
