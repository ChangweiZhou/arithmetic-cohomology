import FaltingsEllipticTheorem7b
import FaltingsArakelovBasePointFree
import RequestProject.Faltings.Support.EllipticUniformization

/-! # E09: Theorem 7(b) with the genus-one uniformization discharged (M20d)

The uniformization hypothesis `U w` of `faltingsElliptic_theorem7b` is discharged by the Jorgenson
session's `ArithCoh.Faltings.Support.faltingsEllipticFibreUniformizationOfGenusOne`
(RP/Faltings/Support/EllipticUniformization.lean), at the Arakelov density
`A w = μ_Ar = complexFibreArakelovAreaDensity` with
* `hbpf` from `complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred` (genus `1 > 0`, `hGI`),
* `hConnected` from `complexRationalPoint_preconnected`.

So `τ_w` is now a definite term (`faltingsEllipticGenusOneUniformization … |>.τ`), not a field of a
hypothesis. The `dz` fields of the archimedean input are also discharged: the normalised form
`ellipticUnifXSigmaForm` is `dz` for that uniformization
(`faltingsEllipticGenusOneUniformization_isDz`), and `FaltingsEllipticArchimedeanInput.ofGenusOne`
builds the input from the T1-N metric identification and the Deligne section alone.

Main result: `faltingsElliptic_theorem7b_genusOne`.
-/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module IsDedekindDomain
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether ArithCoh.Faltings.Support
open scoped Classical BigOperators TensorProduct Real

namespace ArithCoh.Faltings.Elliptic

variable {K : Type} [Field K] [NumberField K]

section Fibre

variable {C : ProjectiveFlatRelativeCurve K} {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  (hGI : GeometricallyIrreducible (genericFibreMap C)) (σ : K →+* ℂ)

include hGI

local instance faltingsEllipticGenusOneTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- `hbpf` at genus one (`complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred`). -/
theorem faltingsEllipticGenusOne_basePointFree
    (hg : complexFibreAnalyticGenus C σ hSmooth = 1) :
    ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth :=
  complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred C σ hSmooth hGI (by rw [hg]; exact one_pos)

/-- The Arakelov area density `μ_Ar` of a genus-one `X_σ`. -/
abbrev faltingsEllipticGenusOneDensity (hg : complexFibreAnalyticGenus C σ hSmooth = 1) :
    ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) :=
  complexFibreArakelovAreaDensity C σ hSmooth (faltingsEllipticGenusOne_basePointFree hGI σ hg)

/-- **The uniformization of a genus-one `X_σ`** (Jorgenson session). -/
def faltingsEllipticGenusOneUniformization (hg : complexFibreAnalyticGenus C σ hSmooth = 1) :
    FaltingsEllipticFibreUniformization C σ hSmooth (faltingsEllipticGenusOneDensity hGI σ hg) :=
  faltingsEllipticFibreUniformizationOfGenusOne (complexRationalPoint_preconnected C σ hSmooth hGI)
    hg (faltingsEllipticGenusOne_basePointFree hGI σ hg)

/-- The normalised form `ω` of the uniformization (the form `dz`). -/
def faltingsEllipticGenusOneDz (hg : complexFibreAnalyticGenus C σ hSmooth = 1) :
    ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth :=
  haveI := complexRationalPoint_preconnected C σ hSmooth hGI
  ellipticUnifXSigmaForm hg

/-- `ω` is `dz` for the uniformization: `ωᵢ(φᵢ(coord u)) · (φᵢ ∘ coord)′(u) = 1`. -/
theorem faltingsEllipticGenusOneUniformization_isDz
    (hg : complexFibreAnalyticGenus C σ hSmooth = 1) :
    (faltingsEllipticGenusOneUniformization hGI σ hg).IsDz
      (faltingsEllipticGenusOneDz hGI σ hg) := by
  haveI := complexRationalPoint_preconnected C σ hSmooth hGI
  intro i u hu
  have hu' : ellipticUnifXSigmaCoord hg u ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source := hu
  have h := (ellipticUnifXSigma_chart hg i hu').1
  change (ellipticUnifXSigmaForm hg).val i (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i (ellipticUnifXSigmaCoord hg u)) *
    deriv (fun v => complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i (ellipticUnifXSigmaCoord hg v)) u = 1
  rw [h.deriv]
  exact mul_inv_cancel₀ (ellipticUnifXSigmaForm_val_ne_zero hg i
    ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).map_source hu'))

end Fibre

/-- The archimedean input over the genus-one uniformization, with `dz` discharged: only the T1-N
metric identification `metric` and the Deligne section `section_eq` remain. -/
def FaltingsEllipticArchimedeanInput.ofGenusOne {C : ProjectiveFlatRelativeCurve K}
    {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
    (hGI : GeometricallyIrreducible (genericFibreMap C))
    (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K) (s : K) (w : InfinitePlace K)
    (hg : complexFibreAnalyticGenus C w.embedding hSmooth = 1)
    (P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (frame : ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth) (coeff : ℂ)
    (frame_eq : frame = coeff • faltingsEllipticGenusOneDz hGI w.embedding hg)
    (metric : lam1.logMetric w = Real.log (faltingsEllipticL2Norm P frame))
    (section_eq : w.embedding s * coeff ^ 12 =
      (ArithCoh.Deligne.FRR.frrTauPeriodPair
          ⟨(faltingsEllipticGenusOneUniformization hGI w.embedding hg).τ,
            (faltingsEllipticGenusOneUniformization hGI w.embedding hg).im_pos⟩).g₂ ^ 3 -
        27 * (ArithCoh.Deligne.FRR.frrTauPeriodPair
          ⟨(faltingsEllipticGenusOneUniformization hGI w.embedding hg).τ,
            (faltingsEllipticGenusOneUniformization hGI w.embedding hg).im_pos⟩).g₃ ^ 2) :
    FaltingsEllipticArchimedeanInput lam1 s w P
      (faltingsEllipticGenusOneUniformization hGI w.embedding hg) where
  dz := faltingsEllipticGenusOneDz hGI w.embedding hg
  isDz := faltingsEllipticGenusOneUniformization_isDz hGI w.embedding hg
  frame := frame
  coeff := coeff
  frame_eq := frame_eq
  metric := metric
  section_eq := section_eq

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance faltingsEllipticTheorem7bGenusOneTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding

/-- **Theorem 7(b) (p. 419) with the uniformization discharged**: for `A = μ_Ar` and genus one at
every infinite place, `χ(ω̂) = (1/12)(Σᶠ_v δ_v + Σ_w ε_w (-log((2π)¹² ‖Δ‖(τ_w))))`, where
`τ_w = (faltingsEllipticGenusOneUniformization hGI w.embedding (hg w)).τ`.
Hypotheses: `M` (N02 at `g = 1`, N04: Deligne), `hg` (analytic genus one), `Ar` (T1-N and the
Deligne section; build it with `FaltingsEllipticArchimedeanInput.ofGenusOne`), `hlam1` (X02, T1-N,
A06). -/
theorem faltingsElliptic_theorem7b_genusOne
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C₀ w.embedding (complexLine C₀ w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (omegaHat : RR.Divisor C₀)
    (hg : ∀ w : InfinitePlace K, complexFibreAnalyticGenus C₀ w.embedding hSmooth = 1)
    (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K)
    (M : FaltingsEllipticMumfordInput C₀ lam1)
    (Ar : ∀ w : InfinitePlace K, FaltingsEllipticArchimedeanInput lam1 M.s w (P w)
      (faltingsEllipticGenusOneUniformization hGI w.embedding (hg w)))
    (hlam1 : lam1.degree =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P
        (fun w => faltingsEllipticGenusOneDensity hGI w.embedding (hg w))
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P
        (fun w => faltingsEllipticGenusOneDensity hGI w.embedding (hg w))
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 *
            faltingsEllipticDeltaNorm
              (faltingsEllipticGenusOneUniformization hGI w.embedding (hg w)).τ)) :=
  faltingsElliptic_theorem7b C hregular hdim hSmooth P
    (fun w => faltingsEllipticGenusOneDensity hGI w.embedding (hg w)) ν0 hν0Hom hν0Pos hGI omegaHat
    lam1 M (fun w => faltingsEllipticGenusOneUniformization hGI w.embedding (hg w)) Ar hlam1

end ArithCoh.Faltings.Elliptic
