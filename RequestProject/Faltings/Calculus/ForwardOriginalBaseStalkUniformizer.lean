import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalFactorPoints
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Faltings §2: construct a uniformizer in the ACTUAL arithmetic base stalk

Previous source-local results were conditional on an arbitrary
element r of O_(Spec O_K,v) that generates its maximal ideal.
But the base is the ORIGINAL number-field ring of integers,
hence a Dedekind domain, and v is a genuine NONZERO prime.

Pinned Mathlib proves:
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain

Thus the ORIGINAL base local ring O_(Spec O_K,v), canonically
isomorphic via Spec.stalkIso to (O_K)_v, has a principal,
nonzero maximal ideal. This file builds its uniformizer
from the actual DVR and transfers the generator by that
canonical ring equivalence.

No assumption of a uniformizer, artificial local parameter,
or value of any arithmetic pairing is introduced.

The result gives a genuine regular r at each original
nonzero finite base prime v with:
   maximalIdeal O_(Spec O_K,v) = (r),
   IsRegular r.

This removes the hMax and regularity existence gates
from the local-to-global vertical-factor support machinery.
The remaining geometric gates concern Cartier generators
and global Weil divisor factor gluing ON THE SURFACE.

Source WIP, without Lean compilation.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- At the TRUE number-field finite prime v, construct an
actual base SCHEME STALK uniformizer r and prove the
base-local maximal ideal is (r), with r a nonzerodivisor.

Uses only the pinned Dedekind-local DVR theorem and
the canonical Spec.stalkIso, not chosen auxiliary scalars. -/
theorem originalFinitePrime_baseStalk_exists_regularUniformizer
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
        (originalFiniteBasePrime v),
      IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
          (originalFiniteBasePrime v)) =
        Ideal.span {r} ∧ IsRegular r := by
  let vp := originalFiniteBasePrime v
  let L := Localization.AtPrime v.asIdeal
  let B := (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk vp
  let α : B ≃+* L :=
    (Spec.stalkIso (CommRingCat.of (𝓞 K)) vp).commRingCatIsoToRingEquiv
  letI : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (𝓞 K) v.ne_bot L
  letI : IsPrincipalIdealRing L :=
    ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime L).mp
      (inferInstance : IsDiscreteValuationRing L)).1
  obtain ⟨a, ha⟩ :=
    (IsPrincipalIdealRing.principal
      (IsLocalRing.maximalIdeal L))
  have hMaxL : IsLocalRing.maximalIdeal L = Ideal.span {a} :=
    ha.symm
  have hMaxL_neBot : IsLocalRing.maximalIdeal L ≠ ⊥ := by
    intro hbot
    have hField : IsField L :=
      (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hbot
    exact (IsLocalization.AtPrime.not_isField
      (𝓞 K) v.ne_bot L) hField
  have haNe : a ≠ 0 := by
    intro ha0
    have hbot : IsLocalRing.maximalIdeal L = ⊥ := by
      simpa [ha0] using hMaxL
    exact hMaxL_neBot hbot
  let r : B := α.symm a
  have hMaxComap :
      (IsLocalRing.maximalIdeal L).comap α.toRingHom =
        IsLocalRing.maximalIdeal B := by
    apply Ideal.ext
    intro b
    change α b ∈ IsLocalRing.maximalIdeal L ↔
      b ∈ IsLocalRing.maximalIdeal B
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff]
    constructor
    · intro h bUnit
      exact h (bUnit.map α.toRingHom)
    · intro h abUnit
      have bUnit : IsUnit (α.symm (α b)) :=
        abUnit.map α.symm.toRingHom
      exact h (by simpa using bUnit)
  have hComapPrincipal :
      (Ideal.span ({a} : Set L)).comap α.toRingHom =
        Ideal.span ({r} : Set B) := by
    apply Ideal.ext
    intro b
    change α b ∈ Ideal.span {a} ↔ b ∈ Ideal.span {r}
    constructor
    · intro hb
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb
      apply Ideal.mem_span_singleton'.mpr
      refine ⟨α.symm c, ?_⟩
      apply α.injective
      simpa [r] using hc
    · intro hb
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb
      apply Ideal.mem_span_singleton'.mpr
      refine ⟨α c, ?_⟩
      simpa [r] using congrArg α hc
  have hMax : IsLocalRing.maximalIdeal B =
      Ideal.span {r} := by
    rw [← hMaxComap, hMaxL]
    exact hComapPrincipal
  have hrNe : r ≠ 0 := by
    intro hr
    apply haNe
    have h := congrArg α hr
    simpa [r] using h.symm
  have hrReg : IsRegular r := by
    have hRegL : IsRegular a :=
      IsRegular.of_ne_zero haNe
    constructor
    · intro b c hbc
      apply α.injective
      apply hRegL.left
      simpa [r] using congrArg α hbc
    · intro b c hbc
      apply α.injective
      apply hRegL.right
      simpa [r] using congrArg α hbc
  exact ⟨r, hMax, hrReg⟩

end ArithCoh.Faltings.Calculus
