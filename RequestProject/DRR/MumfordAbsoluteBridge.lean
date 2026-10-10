module

public import RequestProject.Moduli.MumfordGlue
public import RequestProject.DRR.HorizontalIteration.AbsoluteReduction
public import Mathlib.Tactic

/-!
# The Mumford moduli-to-arithmetic-Picard bridge for absolute DRR

The geometric relative DRR theorem for horizontal twists is available in
`HorizontalIteration.RelativeRR`. Its absolute form has an explicit
normalization hypothesis

  lambda(O)^12 = kappa * delta    in Pic(O_K).

The project's moduli stream expresses Mumford's relation as triviality of
the system `hodge^12 * deligne⁻¹ * discriminant⁻¹`. This file actually
**connects** the two representations for an identified arithmetic
family. The class calculation uses the existing Picard group operation,
not a fresh abstract additive ledger.

The three comparison equalities are *object-identification* obligations:
they identify Hodge, Deligne self-pairing and discriminant classes from
the moduli system with the corresponding actual arithmetic-curve
classes. In particular, `MumfordDictionary`, `MumfordTwoPrimary`,
and `OddMumfordDatum` still have to be constructed geometrically for
the family. This module does not silently prove these inputs, a
canonical determinant-line comparison, or any metric isometry.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordTwoTorsion
open ArithCoh.Moduli
open ArithCoh.Moduli.MumfordGlue

namespace ArithCoh.DRR.MumfordAbsoluteBridge

universe u

/-- Pointwise triviality of the *actual Mumford system* is exactly the
Picard-class relation with exponent 12 and discriminant sign +1.
No cancellation of 12 and no rationalization occurs. -/
theorem picard_normalization_of_system_triviality
    {R : Type u} [CommRing R] (P : ModuliProblem.{u})
    (M : MumfordData P) (F : StableFamily P.stable R)
    (htriv : (mumfordSystem P M).bundle F = 1) :
    (M.hodge.bundle F)^12 =
      M.deligne.bundle F * M.discriminant.bundle F := by
  change (M.hodge.bundle F)^12 * (M.deligne.bundle F)⁻¹ *
    (M.discriminant.bundle F)⁻¹ = 1 at htriv
  calc
    (M.hodge.bundle F)^12 =
        ((M.hodge.bundle F)^12 * (M.deligne.bundle F)⁻¹ *
          (M.discriminant.bundle F)⁻¹) *
          (M.deligne.bundle F * M.discriminant.bundle F) := by
      simp [mul_assoc, mul_left_comm, mul_comm]
    _ = M.deligne.bundle F * M.discriminant.bundle F := by
      rw [htriv, one_mul]

/-- Specialize the system relation to the actual absolute-DRR Picard
classes. The three named equations are the genuine geometric dictionary
between the moduli family and this arithmetic curve, not a disguised
assumption of the desired twelfth-power normalization. -/
theorem curve_normalization_of_system_triviality
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (P : ModuliProblem.{0}) (M : MumfordData P)
    (F : StableFamily P.stable (𝓞 K))
    (kappa delta : CommRing.Pic (𝓞 K))
    (htriv : (mumfordSystem P M).bundle F = 1)
    (hHodge : M.hodge.bundle F =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve)
    (hDeligne : M.deligne.bundle F = kappa)
    (hDiscriminant : M.discriminant.bundle F = delta) :
    (unitLine C.toProjectiveFlatRelativeCurve).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta := by
  have h := picard_normalization_of_system_triviality P M F htriv
  rw [hHodge, hDeligne, hDiscriminant] at h
  exact h

/-- Existing global Mumford gluing supplies exactly the class-level
normalization used by the absolute geometric DRR, provided its geometric
dictionary and odd/2-primary input are instantiated. -/
theorem curve_normalization_of_global_mumford
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (P : ModuliProblem.{0}) (M : MumfordData P)
    (F : StableFamily P.stable (𝓞 K))
    (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P M K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    (kappa delta : CommRing.Pic (𝓞 K))
    (hHodge : M.hodge.bundle F =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve)
    (hDeligne : M.deligne.bundle F = kappa)
    (hDiscriminant : M.discriminant.bundle F = delta) :
    (unitLine C.toProjectiveFlatRelativeCurve).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta :=
  curve_normalization_of_system_triviality C P M F kappa delta
    ((global_mumford_comparison P M K I0 Pdl Dd dict h2 hodd).trivClass F)
    hHodge hDeligne hDiscriminant

/-- The concrete *positive horizontal* twelfth-power DRR formula
now consumes the original Mumford gluing comparison through the actual
Picard-class dictionary, rather than another standalone `hmum` premise. -/
theorem absoluteRR_up_of_global_mumford
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (P : ModuliProblem.{0}) (M : MumfordData P)
    (F : StableFamily P.stable (𝓞 K))
    (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P M K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    (kappa delta : CommRing.Pic (𝓞 K))
    (hHodge : M.hodge.bundle F =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve)
    (hDeligne : M.deligne.bundle F = kappa)
    (hDiscriminant : M.discriminant.bundle F = delta)
    (n : ℕ) :
    ((unitLine C.toProjectiveFlatRelativeCurve).upIter C.toProjectiveFlatRelativeCurve E n).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta *
        (selfNorm C.toProjectiveFlatRelativeCurve E ^ (n*n) *
          (((omegaLine C).norm C.toProjectiveFlatRelativeCurve E)⁻¹) ^ n) ^ 6 :=
  absoluteRR_up_of_mumford C E kappa delta
    (curve_normalization_of_global_mumford C P M F I0 Pdl Dd dict h2 hodd
      kappa delta hHodge hDeligne hDiscriminant) n

/-- The corresponding *negative horizontal* twelfth-power DRR formula,
with the same unmodified geometric normalization and sign convention. -/
theorem absoluteRR_down_of_global_mumford
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (P : ModuliProblem.{0}) (M : MumfordData P)
    (F : StableFamily P.stable (𝓞 K))
    (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P M K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    (kappa delta : CommRing.Pic (𝓞 K))
    (hHodge : M.hodge.bundle F =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve)
    (hDeligne : M.deligne.bundle F = kappa)
    (hDiscriminant : M.discriminant.bundle F = delta)
    (n : ℕ) :
    ((unitLine C.toProjectiveFlatRelativeCurve).downIter C.toProjectiveFlatRelativeCurve E n).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta *
        (selfNorm C.toProjectiveFlatRelativeCurve E ^ (n*n) *
          (omegaLine C).norm C.toProjectiveFlatRelativeCurve E ^ n) ^ 6 :=
  absoluteRR_down_of_mumford C E kappa delta
    (curve_normalization_of_global_mumford C P M F I0 Pdl Dd dict h2 hodd
      kappa delta hHodge hDeligne hDiscriminant) n

end ArithCoh.DRR.MumfordAbsoluteBridge
