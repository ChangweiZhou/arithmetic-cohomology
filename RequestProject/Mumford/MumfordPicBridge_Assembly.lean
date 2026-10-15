module

public import RequestProject.Mumford.MumfordPicBridge

/-!
# The Pic-level Mumford bridge: assembly

Thin assembly for the gap #3 Pic-level `hmum` bridge. It imports the two
lemma files:
- `MumfordPicBridge_Defs`: `MumfordFiberIdentification` (named geometric
  hypothesis — the exact missing fiber identification);
- `MumfordPicBridge`: the transfer theorems
  `pic_hmum_of_system_trivial` / `pic_hmum_of_global_mumford`.

## What is proved vs assumed (auditor gap #3 ledger)

**Proved** (exit 0, no sorry): from the system-level global Mumford
comparison plus the fiber identification, the Pic-level Mumford
normalization `λ(𝒪)^12 = κ · Δ` in `CommRing.Pic (𝓞 K)` — exactly the
`hmum` hypothesis that `absoluteRR_up_of_mumford` /
`absoluteRR_down_of_mumford` need.

**Assumed (named, never `sorry`)** — the precise remaining obstruction:
- `MumfordFiberIdentification` — NEW (this stream): realizing the
  arithmetic curve as a stable family and identifying the system fibers
  (Hodge / Deligne / discriminant) with the DRR-formalism Picard classes.
  This is the one piece that was missing entirely; it is now named
  precisely and is the exact obstruction, neither more nor less.
- `MumfordDictionary` (from `MumfordGlue_Dictionary`) — lattice-to-system
  dictionary (fibers of `Λ, D, Δ` + pullback compatibility).
- `MumfordTwoPrimary` (from `MumfordTwoTorsion_TwoPrimary`) — 2-primary
  datum; the integral issue at 2 is isolated here and in the defect
  modules (`MumfordTwoTorsion_Defect`).
- `OddMumfordDatum` (from `MumfordTwoTorsion`) — odd-exponent datum killing
  the 2-torsion defect.

Nothing else. In particular the transfer itself
(`Λ^12 · D⁻¹ · Δ⁻¹ = 1` + fiber ids `⊢ λ^12 = κ * Δ`) is pure proved
group algebra.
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

/-- **Master theorem: the Pic-level Mumford normalization.** Dictionary +
    2-primary + odd datum (giving the global system comparison) plus the
    named fiber identification `⊢ hmum` in `CommRing.Pic (𝓞 K)` — the exact
    hypothesis consumed by the absolute reduction. -/
theorem mumford_pic_bridge (P : ModuliProblem.{0}) (M : MumfordData P)
    (C : LCIProjectiveFlatRelativeCurve K)
    (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P M K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    (fid : MumfordFiberIdentification P M C) :
    (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 12
      = fid.kappa * fid.delta :=
  pic_hmum_of_global_mumford P M C I0 Pdl Dd dict h2 hodd fid

end ArithCoh.Mumford.PicBridge
