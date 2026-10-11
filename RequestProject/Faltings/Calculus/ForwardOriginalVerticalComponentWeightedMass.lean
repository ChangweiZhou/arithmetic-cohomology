import RequestProject.Faltings.Calculus.ForwardOriginalVerticalComponentLocalLength
import RequestProject.Faltings.Calculus.ForwardVerticalComponentFiniteMultiplicity
import RequestProject.Faltings.Calculus.ForwardOriginalFibreResidueFinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Faltings 1984 forward §2: true vertical-fibre intersection is multiplicity-weighted

The earlier sweep proved the WHOLE vertical-fibre finite arithmetic
intersection as an actual sum over the genuine meeting points
  W_v = (E.ι≫C.f).fiber(v),

  Σ_(z∈W_v) length_(O_X,xz)
      (O_X,xz/(I_H+I_v)) · log #κ(x_z).

The preceding component module proved locally, using the ORIGINAL
DRR horizontal divisor E.flat, and a LOCAL WEIL factorization
of the TRUE vertical-fibre equation π_z,

  length_(O_X,xz)(O_X,xz/(I_H+I_v))
     = Σ_(i∈s) m_i · length_(O_X,xz)(O_X,xz/(e_z,t_(i,z))).

This file performs the missing arithmetically weighted GLOBAL
step: safely pass from ℕ∞ to finite ℕ, then exchange the
ACTUAL finite geometric point sum with the finite component sum.

The resulting formula is the finite-place Cartier/Weil
multiplicity law:
  (E . X_v)_fin =
      Σ_(i∈s) m_i · (Σ_(z∈W_v)
        length_(O_X,xz) O_X,xz/(e_z,t_(i,z)) · log #κ(x_z)).

It DOES NOT simply assume an intersection pairing to be linear.
Every arithmetic coefficient is an original local quotient
length and uses the original surface residue-field cardinality.

Geometric inputs are explicit original stalk Cartier generators
and local factorization of the original vertical fibre with
a fixed finite set s of component labels. The proper
global Weil-prime/component correspondence for s is the
next geometric obligation, not silently proved here.

The sole other condition is the existing actual-stalk hKernel
which ALREADY gives finite whole-fibre local lengths from the
original finite-flat meeting scheme. No hLength or numerical
intersection-value equality is assumed.

Source-only Lean WIP; no compiler/kernel claim.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.Mumford.SurfaceCartierIntersection
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- Pure finite-sum arithmetic needed to reorder the two TRUE
geometric finite sums after the local Cartier quotient lengths
have been proved finite. No intersection-theory assumption. -/
theorem naturalMultiplicity_weightedDoubleSum
    {ι Z : Type*} [Fintype Z]
    (s : Finset ι) (m : ι → ℕ)
    (L : ι → Z → ℕ) (weight : Z → ℝ) :
    (∑ z : Z, ((∑ i ∈ s, m i * L i z : ℕ) : ℝ) * weight z) =
      ∑ i ∈ s, (m i : ℝ) *
        ∑ z : Z, (L i z : ℝ) * weight z := by
  classical
  calc
    _ = ∑ z : Z, ∑ i ∈ s,
          ((m i : ℝ) * (L i z : ℝ)) * weight z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Nat.cast_sum, Finset.sum_mul]
      simp only [Nat.cast_mul]
    _ = ∑ i ∈ s, ∑ z : Z,
          ((m i : ℝ) * (L i z : ℝ)) * weight z :=
      Finset.sum_comm
    _ = ∑ i ∈ s, (m i : ℝ) *
          ∑ z : Z, (L i z : ℝ) * weight z := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

variable {K : Type*} [Field K] [NumberField K]

/-- On the ORIGINAL arithmetic surface, the complete finite-place
H×whole-vertical-fibre contribution is the SUM of actual local
Cartier intersections with the local vertical component factors,
weighted by their genuine multiplicities.

This is a source-specific instantiation, not a newly invented
`IntersectionPairing`, arbitrary affine surface, or a theorem
assuming its own arithmetic numerical equality. -/
theorem originalHorizontalVertical_actualContribution_eq_verticalComponentMass
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {ι : Type*}
    (s : Finset ι) (m : ι → ℕ)
    (h : (z : originalHorizontalVerticalMeetingScheme C E
       (originalFiniteBasePrime v)) →
      C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))
    (π : (z : originalHorizontalVerticalMeetingScheme C E
       (originalFiniteBasePrime v)) →
      C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))
    (r : (z : originalHorizontalVerticalMeetingScheme C E
       (originalFiniteBasePrime v)) →
      (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
        ((E.ι ≫ C.f)
          ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)))
    (hr : ∀ z, IsRegular (r z))
    (t : ι → (z : originalHorizontalVerticalMeetingScheme C E
       (originalFiniteBasePrime v)) →
      C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))
    (u : (z : originalHorizontalVerticalMeetingScheme C E
       (originalFiniteBasePrime v)) →
      (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))ˣ)
    (hHorizontal : ∀ z,
      RingHom.ker (E.ι.stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom =
      firstIdeal
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)) (h z))
    (hVertical : ∀ z,
      originalHorizontalVertical_localVerticalIdeal C E
        (originalFiniteBasePrime v) z =
      firstIdeal
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)) (π z))
    (hπBase : ∀ z,
      (E.ι.stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom (π z) =
      ((E.ι ≫ C.f).stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom (r z))
    (hπFactor : ∀ z,
      π z =
        (u z : C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)) *
          ∏ i ∈ s, (t i z) ^ m i)
    (hKernel : ∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    originalHorizontalVertical_finiteContribution_of_onlyFibreKernel
      C E v hKernel =
    ∑ i ∈ s, (m i : ℝ) *
      ∑ z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v),
        ((finiteCartierIntersectionLength
          (C.X.presheaf.stalk
            (originalHorizontalVerticalMeetingImmersion C E
              (originalFiniteBasePrime v) z))
          (h z) (t i z)).toNat : ℝ) *
          Real.log
            (surfacePointResidueCard C.X
              (originalHorizontalVerticalMeetingImmersion C E
                (originalFiniteBasePrime v) z) : ℝ) := by
  classical
  let vp := originalFiniteBasePrime v
  let W := originalHorizontalVerticalMeetingScheme C E vp
  letI : Finite W := originalHorizontalVerticalMeeting_finite C E vp
  letI : Fintype W := Fintype.ofFinite _
  have hLocal (z : W) :
      (originalHorizontalVertical_localIntersectionLength C E vp z).toNat =
        ∑ i ∈ s, m i *
          (finiteCartierIntersectionLength
            (C.X.presheaf.stalk
              (originalHorizontalVerticalMeetingImmersion C E vp z))
            (h z) (t i z)).toNat := by
    have hEq :=
      originalHorizontalVertical_localLength_eq_componentSum
        C E v z (h z) (π z) (r z)
        (hr z) (hHorizontal z) (hVertical z)
        (hπBase z) s (fun i => t i z) m (u z)
        (hπFactor z)
    have hFinite :
        originalHorizontalVertical_localIntersectionLength C E vp z ≠ ⊤ :=
      originalHorizontalVertical_localLength_finite_of_fibreKernel
        C E v z (hKernel z)
    have hSum :
        (∑ i ∈ s, (m i : ℕ∞) *
          finiteCartierIntersectionLength
            (C.X.presheaf.stalk
              (originalHorizontalVerticalMeetingImmersion C E vp z))
            (h z) (t i z)) ≠ ⊤ := by
      rw [← hEq]
      exact hFinite
    rw [hEq, enat_toNat_sum_of_ne_top s
      (fun i => (m i : ℕ∞) *
        finiteCartierIntersectionLength
          (C.X.presheaf.stalk
            (originalHorizontalVerticalMeetingImmersion C E vp z))
          (h z) (t i z)) hSum]
    simp only [ENat.toNat_mul, ENat.toNat_coe]
  unfold originalHorizontalVertical_finiteContribution_of_onlyFibreKernel
    originalHorizontalVertical_finiteContribution_of_fibreKernel
    originalHorizontalVertical_finiteContribution
  change (∑ z : W,
      ((originalHorizontalVertical_localIntersectionLength C E vp z).toNat : ℝ) *
      Real.log (surfacePointResidueCard C.X
        (originalHorizontalVerticalMeetingImmersion C E vp z) : ℝ)) =
      ∑ i ∈ s, (m i : ℝ) *
        ∑ z : W,
          ((finiteCartierIntersectionLength
            (C.X.presheaf.stalk
              (originalHorizontalVerticalMeetingImmersion C E vp z))
            (h z) (t i z)).toNat : ℝ) *
            Real.log (surfacePointResidueCard C.X
              (originalHorizontalVerticalMeetingImmersion C E vp z) : ℝ)
  calc
    _ = ∑ z : W,
          ((∑ i ∈ s, m i *
            (finiteCartierIntersectionLength
              (C.X.presheaf.stalk
                (originalHorizontalVerticalMeetingImmersion C E vp z))
              (h z) (t i z)).toNat : ℕ) : ℝ) *
          Real.log (surfacePointResidueCard C.X
            (originalHorizontalVerticalMeetingImmersion C E vp z) : ℝ) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hLocal z]
    _ = _ :=
      naturalMultiplicity_weightedDoubleSum s m
        (fun i z => (finiteCartierIntersectionLength
          (C.X.presheaf.stalk
            (originalHorizontalVerticalMeetingImmersion C E vp z))
          (h z) (t i z)).toNat)
        (fun z => Real.log (surfacePointResidueCard C.X
          (originalHorizontalVerticalMeetingImmersion C E vp z) : ℝ))

end ArithCoh.Faltings.Calculus
