module

public import RequestProject.DRR.FractionFieldPicardTransport
public import RequestProject.DRR.ModuleDet
public import RequestProject.DRR.MumfordS4ModuliModel
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Exact determinant-ideal obligation for the two fraction-field conventions

The prior `hFraction` hypothesis equated two Picard classes. This file
reduces that equality, via the *actual Steinitz construction*, to the
explicit equation between determinant ideals after transport along an
R-algebra equivalence of fraction fields.

There are three noncircular levels:

1. A principal-factor relation between the two chosen determinant ideals
   implies equality of the original Steinitz Picard classes.
2. Those Steinitz equalities for degree-zero and degree-one modules
   imply fraction-field independence of the two-term determinant.
3. On the original S4 projective model, the preceding statement is
   exactly the `hFraction` required by absolute Mumford normalization.

The algebraic result in (1) is reduced to the *unconditional*
`FractionFieldPicard.unitsToPic_mapSubmoduleUnit` and the
existing determinant basis-change/principal-factor theorem.

**The principal-factor relation itself has not yet been derived**
from the canonical semilinear tensor comparison between fraction fields.
That is the one honest remaining fraction-field linear-algebra theorem.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.DRR.FractionFieldSteinitz

universe v

variable {R : Type v} {K L : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra R L] [IsFractionRing R L]

/-- Explicit determinant-ideal transport through an R-algebra equivalence
is sufficient for Steinitz class independence, even when the chosen
generic-fibre bases have different index types. -/
theorem stClass_eq_of_principal_detIdeal_transport
    (T : Type*) [AddCommGroup T] [Module R T] [Module.Finite R T]
    (e : K ≃ₐ[R] L)
    (htransport :
      ∃ x : L, x ≠ 0 ∧
        detIdeal (canBasis R L T) (canLattice R L T) =
          Submodule.span R {x} *
            Submodule.map e.toLinearMap
              (detIdeal (canBasis R K T) (canLattice R K T))) :
    stClass R K T = stClass R L T := by
  classical
  obtain ⟨x, hx, heq⟩ := htransport
  change detClass (canBasis R K T) (canLattice R K T)
      (isUnit_canLattice R K T) =
    detClass (canBasis R L T) (canLattice R L T)
      (isUnit_canLattice R L T)
  exact FractionFieldPicard.detClass_eq_of_detIdeal_principal_map
    e (canBasis R K T) (canBasis R L T)
      (canLattice R K T) (canLattice R L T)
      (isUnit_canLattice R K T) (isUnit_canLattice R L T)
      x hx heq

/-- Fraction-field independence for an *actual two-term differential*,
given field independence of the Steinitz classes of its original
degree-zero and degree-one modules. Neither differential nor terms
are replaced. -/
theorem lambdaClass_eq_of_stClass_field
    {P0 P1 : Type*} [AddCommGroup P0] [Module R P0]
    [AddCommGroup P1] [Module R P1]
    [Module.Finite R P0] [Module.Finite R P1]
    (d : P0 →ₗ[R] P1)
    (h0 : stClass R K P0 = stClass R L P0)
    (h1 : stClass R K P1 = stClass R L P1) :
    lambdaClass K d = lambdaClass L d := by
  change stClass R K P0 * (stClass R K P1)⁻¹ =
    stClass R L P0 * (stClass R L P1)⁻¹
  rw [h0, h1]

/-- The analogous fraction-field independence of the determinant of
an arbitrary finitely presented module uses *the same presentation*
and its Steinitz-class identities; no extra Schanuel argument is
needed because presentation independence is already proved. -/
theorem modDet_eq_of_presentation_stClass_field
    {T : Type v} [AddCommGroup T] [Module R T] [Module.Finite R T]
    (P : Presentation R T)
    (hA : stClass R K P.A = stClass R L P.A)
    (hB : stClass R K P.B = stClass R L P.B) :
    modDet (R := R) K T = modDet (R := R) L T := by
  rw [modDet_eq K P, modDet_eq L P]
  change stClass R K P.B * (stClass R K P.A)⁻¹ =
    stClass R L P.B * (stClass R L P.A)⁻¹
  rw [hA, hB]

section S4

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
  {C0 C1 : Type u} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1]
  {d : C0 →ₗ[R] C1}

/-- The exact S4 `hFraction` comparison follows from the
principal-factor determinant-ideal relations on the *actual terms*
P⁰ and P¹. These relations are explicit tuple/basis transport
targets and do not mention Picard classes or Mumford/DRR. -/
theorem s4_detComplex_eq_modelLambda_of_principal_transports
    (M : ArithCoh.FiniteProjectiveModel R d)
    (e : FractionRing R ≃ₐ[R] F)
    (h0 :
      ∃ x : F, x ≠ 0 ∧
        detIdeal (canBasis R F M.P0) (canLattice R F M.P0) =
          Submodule.span R {x} *
            Submodule.map e.toLinearMap
              (detIdeal (canBasis R (FractionRing R) M.P0)
                (canLattice R (FractionRing R) M.P0)))
    (h1 :
      ∃ x : F, x ≠ 0 ∧
        detIdeal (canBasis R F M.P1) (canLattice R F M.P1) =
          Submodule.span R {x} *
            Submodule.map e.toLinearMap
              (detIdeal (canBasis R (FractionRing R) M.P1)
                (canLattice R (FractionRing R) M.P1))) :
    ArithCoh.Moduli.detComplexClass
      (MumfordS4ModuliModel.ofFiniteProjectiveModel M) =
        modelLambdaClass F M := by
  letI := M.acg0
  letI := M.mod0
  letI := M.fin0
  letI := M.acg1
  letI := M.mod1
  letI := M.fin1
  have p0 : stClass R (FractionRing R) M.P0 = stClass R F M.P0 :=
    stClass_eq_of_principal_detIdeal_transport M.P0 e h0
  have p1 : stClass R (FractionRing R) M.P1 = stClass R F M.P1 :=
    stClass_eq_of_principal_detIdeal_transport M.P1 e h1
  calc
    ArithCoh.Moduli.detComplexClass
        (MumfordS4ModuliModel.ofFiniteProjectiveModel M) =
        modelLambdaClass (FractionRing R) M :=
      MumfordS4ModuliModel.detComplexClass_ofFiniteProjectiveModel M
    _ = modelLambdaClass F M :=
      lambdaClass_eq_of_stClass_field M.d p0 p1

end S4

end ArithCoh.DRR.FractionFieldSteinitz
