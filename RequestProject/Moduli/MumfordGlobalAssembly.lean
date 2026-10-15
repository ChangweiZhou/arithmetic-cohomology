module

public import RequestProject.Mumford.MumfordPicBridge
public import RequestProject.Moduli.TwoPrimarySharp
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma4

/-!
# Global Mumford assembly: the unified interface

Gap #3 facade. The seven existing modules prove the Mumford comparison in
two formalisms (lattice `DetLattice`, system `LineBundleSystem`); the two
`MumfordPicBridge` files add the Pic-level transfer. This assembly is the
single coherent interface:

- `MumfordBridgeInput`: all named inputs in one place (dictionary,
  2-primary, odd datum, fiber identification), each documented.
- `mumford_hmum`: bridge inputs `⊢ hmum` in `CommRing.Pic (𝓞 K)`.
- `absoluteRR_up_zero_of_bridge`: bridge inputs discharge the absolute
  reduction at `n = 0` — the ledger's Pic-level `hmum` entry, conditional
  on exactly these named inputs.

What is proved vs assumed: the *bridge* (formalism transfer + 2-primary
analysis) is proved. The remaining gap is the three geometric inputs
(`MumfordDictionary`, `OddMumfordDatum`, `MumfordFiberIdentification`);
the 2-primary input is Mumford 1977 (`MumfordPoweredData`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors
open NumberField

namespace ArithCoh.Moduli.MumfordAssembly

open ArithCoh.Moduli
open ArithCoh.Moduli.MumfordGlue
open ArithCoh.Mumford.PicBridge
open ArithCoh.RelativeCanonical
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordFiniteOrder
open ArithCoh.Mumford.MumfordTwoTorsion
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.Isometry
open ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- All inputs for the Pic-level Mumford bridge, in one place. -/
structure MumfordBridgeInput (P : ModuliProblem.{0}) (M : MumfordData P)
    (C : LCIProjectiveFlatRelativeCurve K) (I0 Pdl Dd : DetLattice K) where
  dict : MumfordDictionary P M K I0 Pdl Dd
  h2 : MumfordTwoPrimary I0 Pdl Dd
  hodd : OddMumfordDatum I0 Pdl Dd
  fid : MumfordFiberIdentification P M C

/-- **Master bridge theorem.** The bridge inputs prove `hmum`:
    `λ(𝒪)^12 = κ * Δ` in `CommRing.Pic (𝓞 K)`. -/
theorem mumford_hmum (P : ModuliProblem.{0}) (M : MumfordData P)
    (C : LCIProjectiveFlatRelativeCurve K)
    (I0 Pdl Dd : DetLattice K)
    (inp : MumfordBridgeInput P M C I0 Pdl Dd) :
    (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 12
      = inp.fid.kappa * inp.fid.delta :=
  pic_hmum_of_global_mumford P M C I0 Pdl Dd inp.dict inp.h2 inp.hodd inp.fid

/-- **End-to-end.** The bridge inputs discharge the absolute reduction at
    `n = 0`: the DRR twelfth-power formula for the structure sheaf. -/
theorem absoluteRR_up_zero_of_bridge (P : ModuliProblem.{0}) (M : MumfordData P)
    (C : LCIProjectiveFlatRelativeCurve K)
    (I0 Pdl Dd : DetLattice K)
    (inp : MumfordBridgeInput P M C I0 Pdl Dd)
    (E : RelEffCartierDivisor C.f) :
    ((unitLine C.toProjectiveFlatRelativeCurve).upIter
        C.toProjectiveFlatRelativeCurve E 0).lambda
        C.toProjectiveFlatRelativeCurve ^ 12
      = inp.fid.kappa * inp.fid.delta :=
  absoluteRR_up_zero C E inp.fid.kappa inp.fid.delta (mumford_hmum P M C I0 Pdl Dd inp)

end ArithCoh.Moduli.MumfordAssembly
