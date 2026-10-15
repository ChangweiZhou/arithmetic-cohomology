module

public import RequestProject.Mumford.MumfordPicBridge_Defs

/-!
# The Pic-level Mumford bridge: transfer theorems

From system-level triviality (`MumfordLocalTriviality`, i.e.
`Λ^12 · D⁻¹ · Δ⁻¹ = 1` in `CommRing.Pic`) plus the fiber identification,
the Pic-level Mumford normalization `hmum : λ^12 = κ * Δ` follows by pure
group algebra. Chaining with `global_mumford_comparison` gives the full
bridge: dictionary + 2-primary + odd + fiber identification `⊢ hmum`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors
open NumberField

namespace ArithCoh.Mumford.PicBridge

open ArithCoh.Moduli
open ArithCoh.Moduli.MumfordGlue
open ArithCoh.RelativeCanonical
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordFiniteOrder
open ArithCoh.Mumford.MumfordTwoTorsion

variable {K : Type} [Field K] [NumberField K]

/-- Transfer: system triviality + fiber identification `⊢ hmum`.
    `Λ^12 * D⁻¹ * Δ⁻¹ = 1` rewrites via the fiber ids to
    `λ^12 * κ⁻¹ * Δ⁻¹ = 1`, whence `λ^12 = κ * Δ`. -/
theorem pic_hmum_of_system_trivial (P : ModuliProblem.{0}) (M : MumfordData P)
    (C : LCIProjectiveFlatRelativeCurve K)
    (triv : MumfordLocalTriviality P M)
    (fid : MumfordFiberIdentification P M C) :
    (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 12
      = fid.kappa * fid.delta := by
  have h2 : (M.hodge.bundle fid.F) ^ 12 * (M.deligne.bundle fid.F)⁻¹ *
      (M.discriminant.bundle fid.F)⁻¹ = 1 := triv.trivClass fid.F
  rw [fid.hodge_eq, fid.deligne_eq, fid.discriminant_eq] at h2
  have h3 : (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 12 *
      (fid.kappa * fid.delta)⁻¹ = 1 := by
    rw [mul_inv_rev, mul_comm (fid.delta⁻¹) (fid.kappa⁻¹), ← mul_assoc]
    exact h2
  have h4 : ((unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 12 *
      (fid.kappa * fid.delta)⁻¹) * (fid.kappa * fid.delta)
      = 1 * (fid.kappa * fid.delta) :=
    congrArg (· * (fid.kappa * fid.delta)) h3
  rw [mul_assoc, inv_mul_cancel, mul_one, one_mul] at h4
  exact h4

/-- **The Pic-level bridge.** Dictionary + 2-primary + odd datum (giving the
    global system comparison) + fiber identification `⊢ hmum` in
    `CommRing.Pic (𝓞 K)` — exactly the hypothesis `absoluteRR_up_zero`
    needs. -/
theorem pic_hmum_of_global_mumford (P : ModuliProblem.{0}) (M : MumfordData P)
    (C : LCIProjectiveFlatRelativeCurve K)
    (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P M K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    (fid : MumfordFiberIdentification P M C) :
    (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 12
      = fid.kappa * fid.delta :=
  pic_hmum_of_system_trivial P M C
    (global_mumford_comparison P M K I0 Pdl Dd dict h2 hodd) fid

end ArithCoh.Mumford.PicBridge
