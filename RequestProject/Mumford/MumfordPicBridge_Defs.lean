module

public import RequestProject.Moduli.MumfordGlue
public import RequestProject.DRR.HorizontalIteration.AbsoluteReduction
public import RequestProject.Mumford.MumfordTwoTorsion
public import RequestProject.Mumford.IntegralLinesOmegaSq

/-!
# The Pic-level Mumford bridge: definitions

Gap #3 assembly (auditor): the global Mumford comparison is proved at the
`LineBundleSystem` level (`global_mumford_comparison`), but the absolute
reduction needs the equality `hmum` in `CommRing.Pic (𝓞 K)`:
`λ(𝒪)^12 = κ · Δ`. The missing link is the **fiber identification**:
realizing the arithmetic curve as a stable family and identifying the
system fibers (Hodge / Deligne / discriminant) with the DRR-formalism
objects (`unitLine.lambda` / `kappa` / `delta`).

`MumfordFiberIdentification` names this geometric input precisely — it is
the exact obstruction to the Pic-level bridge, neither more nor less.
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

/-- **Fiber identification (named geometric hypothesis).** The arithmetic
    curve `C`, realized as a stable family `F` over `𝓞 K`, with the three
    system fibers identified with the DRR-formalism Picard classes:
    Hodge `= λ(𝒪)`, Deligne `= κ`, discriminant `= Δ`.

    This is the precise missing mathematics for the Pic-level bridge: with
    it (plus the dictionary, 2-primary and odd data), `hmum` is a theorem
    (`pic_hmum_of_global_mumford`). Without it, the system-level and
    DRR-level formalisms cannot be compared. -/
structure MumfordFiberIdentification (P : ModuliProblem.{0}) (M : MumfordData P)
    (C : LCIProjectiveFlatRelativeCurve K) where
  F : StableFamily P.stable (𝓞 K)
  hodge_eq : (M.hodge.bundle F) =
    (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve
  kappa : CommRing.Pic (𝓞 K)
  deligne_eq : (M.deligne.bundle F) = kappa
  delta : CommRing.Pic (𝓞 K)
  discriminant_eq : (M.discriminant.bundle F) = delta

end ArithCoh.Mumford.PicBridge
