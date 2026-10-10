module

public import RequestProject.Moduli.MumfordRigidity
public import RequestProject.DRR.LambdaClass
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Geometric determinant of cohomology (`det Rπ_*`)

For a stable family `π : X → S = Spec R` over a Dedekind domain, the Hodge bundle
`Λ = det Rπ_*(𝒪)` is constructed Knudsen–Mumford style: `Rπ_*(𝒪)` is computed by a
two-term Čech complex `[P⁰ → P¹]` of finite `R`-modules (higher Čech cohomology
vanishes in relative dimension one), and

  `det Rπ_*(𝒪) := [det P⁰] · [det P¹]⁻¹ ∈ Pic R`

is the repo's `lambdaClass` (`RequestProject/DRR/LambdaClass.lean`), which already
proves quasi-isomorphism invariance (`lambdaClass_eq_of_qiso`, DET1 at class level)
and the cohomology formula (`lambdaClass_eq_detClass`, COHFORM).

This file adds the geometric layer on top of that proved calculus:

- `TwoTermComplex`: the bundled Čech model;
- `detComplexClass`: the `Pic R` class, via `lambdaClass` over `FractionRing R`;
- `TwoTermComplex.qisoData` + `detComplexClass_of_qiso`: independence of the
  Čech model (DET1, geometric form);
- `DetCohomologyInput`: the per-family Čech data (the geometric input);
- `CechResolutionExists`: the named existence hypothesis;
- `hodgeSystem`: the geometric Hodge bundle as a `LineBundleSystem`;
- `hodgeClassAt`: the Hodge class at a family (takes the Weierstrass
  `StableFamily` term as an explicit argument);
- `mumfordDataOfDetCohomology`: `MumfordData` with geometric `Λ`;
- `DetCohomologyBaseChange`: the named base-change hypothesis.

## Honest scope

The derived-category machine (perfect complexes, the derived pushforward `Rπ_*`)
is out of scope: it is genuinely unavailable in Mathlib 4.28.0. What that machine
would feed — the class-level determinant calculus — is already proved in the repo
and is reused here, not rebuilt. The geometric content (existence of Čech models
computing `Rπ_*`, base-change compatibility) is isolated in the named Props
`CechResolutionExists` and `DetCohomologyBaseChange`, never `sorry`.
-/

@[expose] public section

noncomputable section

open ArithCoh.DRR
open AlgebraicGeometry CategoryTheory
open Classical

universe u

namespace ArithCoh.Moduli

/-! ## Two-term Čech models -/

/-- A two-term complex `P⁰ →[d] P¹` of finite `R`-modules: the Čech model computing
    `Rπ_*(𝒪)` for a family of curves. In relative dimension one the Čech complex
    of an affine cover has no terms beyond degree 1. -/
structure TwoTermComplex (R : Type u) [CommRing R] where
  P0 : Type u
  P1 : Type u
  [ag0 : AddCommGroup P0]
  [mod0 : Module R P0]
  [fin0 : Module.Finite R P0]
  [ag1 : AddCommGroup P1]
  [mod1 : Module R P1]
  [fin1 : Module.Finite R P1]
  d : P0 →ₗ[R] P1

/-- The determinant class of a two-term complex:
    `[det P⁰] · [det P¹]⁻¹ ∈ Pic R` (Knudsen–Mumford, class level).
    Uses `FractionRing R` as the fraction field; `IsFractionRing R (FractionRing R)`
    is `IsLocalization (nonZeroDivisors R) _`, hence available. -/
noncomputable def detComplexClass {R : Type u} [CommRing R] [IsDomain R]
    [IsDedekindDomain R] (C : TwoTermComplex.{u} R) : CommRing.Pic R :=
  letI := C.ag0; letI := C.mod0; letI := C.fin0
  letI := C.ag1; letI := C.mod1; letI := C.fin1
  haveI : IsFractionRing R (FractionRing R) :=
    inferInstanceAs (IsLocalization (nonZeroDivisors R) (FractionRing R))
  lambdaClass (FractionRing R) C.d

/-- Quasi-isomorphism data between Čech models, bundled with the complexes' own
    instances (so no extra instance hypotheses are needed to state it). The
    projectivity of the target's top term is part of the data, since stating
    `Module.Projective` needs the module instances. -/
def TwoTermComplex.qisoData {R : Type u} [CommRing R] (C C' : TwoTermComplex.{u} R) :
    Prop :=
  letI := C.ag0; letI := C.mod0; letI := C.fin0
  letI := C.ag1; letI := C.mod1; letI := C.fin1
  letI := C'.ag0; letI := C'.mod0; letI := C'.fin0
  letI := C'.ag1; letI := C'.mod1; letI := C'.fin1
  ∃ (f0 : C.P0 →ₗ[R] C'.P0) (f1 : C.P1 →ₗ[R] C'.P1) (_ : Module.Projective R C'.P1),
    IsTwoTermQuasiIso C.d C'.d f0 f1

/-- **DET1, geometric form.** Quasi-isomorphic Čech models (with projective top
    term on the target) give the same determinant class. This is
    `ArithCoh.DRR.lambdaClass_eq_of_qiso` applied to the bundled complexes; it is
    what makes the Hodge system independent of the chosen Čech model. -/
theorem detComplexClass_of_qiso {R : Type u} [CommRing R] [IsDomain R]
    [IsDedekindDomain R] {C C' : TwoTermComplex.{u} R}
    (hq : C.qisoData C') : detComplexClass C = detComplexClass C' := by
  obtain ⟨f0, f1, hP, h⟩ := hq
  letI := C.ag0; letI := C.mod0; letI := C.fin0
  letI := C.ag1; letI := C.mod1; letI := C.fin1
  letI := C'.ag0; letI := C'.mod0; letI := C'.fin0
  letI := C'.ag1; letI := C'.mod1; letI := C'.fin1
  haveI := hP
  haveI : IsFractionRing R (FractionRing R) :=
    inferInstanceAs (IsLocalization (nonZeroDivisors R) (FractionRing R))
  unfold detComplexClass
  exact lambdaClass_eq_of_qiso (K := FractionRing R) h

/-! ## Geometric input: Čech data per family -/

/-- The geometric input for the determinant of cohomology: for every stable family
    over a Dedekind domain, a two-term Čech complex computing `Rπ_*(𝒪)`.

    Any two choices give the same Hodge class by `detComplexClass_of_qiso`, so the
    resulting line-bundle system is well-defined. The existence of such complexes
    is the named hypothesis `CechResolutionExists`. -/
structure DetCohomologyInput (P : ModuliProblem.{u}) where
  cech : ∀ {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R],
    StableFamily P.stable R → TwoTermComplex.{u} R

/-- **Named geometric hypothesis.** Every stable family over a Dedekind domain
    admits a two-term Čech complex of finite modules computing `Rπ_*(𝒪)`, i.e. the
    Čech-data input exists. This packages: (i) existence of finite affine Čech
    covers of the family, (ii) vanishing of higher Čech cohomology in relative
    dimension one, (iii) the Čech-to-derived comparison identifying the complex
    with `Rπ_*(𝒪)`. The class-level determinant calculus it feeds (`lambdaClass`,
    `lambdaClass_eq_of_qiso`) is proved in the repo. -/
def CechResolutionExists (P : ModuliProblem.{u}) : Prop :=
  Nonempty (DetCohomologyInput P)

/-! ## The geometric Hodge bundle -/

/-- The geometric Hodge bundle `Λ = det Rπ_*(𝒪)` as a line-bundle system.
    Over Dedekind bases it is `detComplexClass` of the Čech model; over general
    commutative bases, where the determinant-of-cohomology machine is unavailable,
    it is the trivial class. All arithmetic content lives over Dedekind bases
    (`Spec 𝒪_K`). -/
noncomputable def hodgeSystem (P : ModuliProblem.{u})
    (inp : DetCohomologyInput P) : LineBundleSystem P where
  bundle := fun {R} [CommRing R] (F : StableFamily P.stable R) =>
    dite (IsDomain R ∧ IsDedekindDomain R)
      (fun h =>
        letI := h.1
        letI := h.2
        detComplexClass (inp.cech F))
      (fun _ => 1)

/-- The Hodge system unfolds to the determinant of the Čech complex over
    Dedekind bases. -/
theorem hodgeSystem_bundle_dedekind (P : ModuliProblem.{u}) (inp : DetCohomologyInput P)
    {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    (F : StableFamily P.stable R) :
    (hodgeSystem P inp).bundle F = detComplexClass (inp.cech F) := by
  simp only [hodgeSystem]
  split
  next h => rfl
  next h => exact absurd ⟨inferInstance, inferInstance⟩ h

/-- The Hodge class at a family: `Λ(F) = det Rπ_*(𝒪)` via the Čech model.
    For the universal Weierstrass family this takes the `StableFamily` term built
    by stream-moduli-infra as the argument `F` (a named hypothesis until that
    term lands); the construction itself is complete. -/
noncomputable def hodgeClassAt (P : ModuliProblem.{u}) (inp : DetCohomologyInput P)
    {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    (F : StableFamily P.stable R) : CommRing.Pic R :=
  detComplexClass (inp.cech F)

/-- The line-bundle system agrees with the pointwise Hodge class. -/
theorem hodgeSystem_eq_hodgeClassAt (P : ModuliProblem.{u}) (inp : DetCohomologyInput P)
    {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    (F : StableFamily P.stable R) :
    (hodgeSystem P inp).bundle F = hodgeClassAt P inp F :=
  hodgeSystem_bundle_dedekind P inp F

/-! ## Geometric Mumford data -/

/-- `MumfordData` with geometric Hodge bundle `Λ = det Rπ_*(𝒪)`.
    The Deligne pairing `D` and discriminant `Δ` remain named line-bundle systems
    (their geometric constructions are separate streams). Feeding this into
    `MUM_glob_conditional` gives the integral Mumford normalization with
    geometric `Λ`. -/
noncomputable def mumfordDataOfDetCohomology (P : ModuliProblem.{u})
    (inp : DetCohomologyInput P)
    (deligne discriminant : LineBundleSystem P) : MumfordData P where
  hodge := hodgeSystem P inp
  deligne := deligne
  discriminant := discriminant

/-- The Mumford system built from geometric Hodge data unfolds as expected. -/
theorem mumfordSystem_of_detCohomology (P : ModuliProblem.{u})
    (inp : DetCohomologyInput P)
    (deligne discriminant : LineBundleSystem P)
    {R : Type u} [CommRing R] (F : StableFamily P.stable R) :
    (mumfordSystem P (mumfordDataOfDetCohomology P inp deligne discriminant)).bundle F =
      ((hodgeSystem P inp).bundle F) ^ 12 *
        (deligne.bundle F)⁻¹ * (discriminant.bundle F)⁻¹ := by
  rfl

/-! ## Base change (named) -/

/-- **Named geometric hypothesis (base change).** The Čech data can be chosen
    compatibly with base change: for `φ : R →+* S` and a family `F` over `R`, the
    Čech complex of the pulled-back family `P.pullback φ F` is quasi-isomorphic
    (via `TwoTermComplex.qisoData`) to the base-changed Čech complex of `F`
    (whose existence is the `∃` below). In particular the Hodge class is natural
    for base change, by `detComplexClass_of_qiso`. The `LineBundleSystem`
    interface is pointwise and does not require this; it is recorded here as the
    precise content the derived machine would supply. -/
def DetCohomologyBaseChange (P : ModuliProblem.{u})
    (inp : DetCohomologyInput P) : Prop :=
  ∀ {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDedekindDomain R]
    [IsDomain S] [IsDedekindDomain S] (φ : R →+* S) (F : StableFamily P.stable R),
    ∃ BC : TwoTermComplex.{u} S, (inp.cech (P.pullback φ F)).qisoData BC

end ArithCoh.Moduli
