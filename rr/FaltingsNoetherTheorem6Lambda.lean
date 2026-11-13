import FaltingsNoetherTheorem6Riemann
import FaltingsEllipticTheorem7bGenusOne
import FaltingsLambdaRGammaLine

/-! # N11 / X02: the λ-lines of Theorem 6 and Theorem 7(b) are built, `hlam1`, `hlam2` discharged

`rr/FaltingsLambdaRGammaLine.lean` builds, for an Arakelov divisor `D`, the metrized fractional
line `λ(RΓ(X, O(D)))` (`actualRRGreenLambdaLine`): the determinant of cohomology
`det H⁰ ⊗ (det H¹)⁻¹` over `O_K` (determinant ideals of the actual cohomology modules, with the
torsion of `H^q` through an ideal of norm `#H^q_tors`), with the Green/Theorem-1 metric of
`actualRRGreenHaarChi` at every place, and proves `deg λ(RΓ(O(D))) = χ(D)`
(`actualRRGreenLambdaLine_degree`).

Here, at the canonical choices of rr/FaltingsNoetherTheorem6Printed.lean:
* `faltingsCanonicalLambdaOmega X = λ(RΓ(X, ω̂))`, `faltingsCanonicalLambdaOmega2 X = λ(RΓ(X, 2ω̂))`
  (Deligne's `λ₁ = det Rπ_*ω`, `λ₂ = det Rπ_*ω^{⊗2}`; `det Rπ_*ω = det π_*ω ⊗ (R¹π_*ω)⁻¹` and
  `R¹π_*ω ≅ O_K` is the classical trace, A06);
* `faltingsCanonicalLambdaNormalization g detNorm`: the canonical normalization with these λ-fields;
* `faltingsCanonicalLambdaOmega_degree`, `…Omega2_degree`: the N11 degrees `χ(ω̂)`, `χ(ω̂ + ω̂)`;
* **`faltingsNoether_theorem6_lambda`**: Theorem 6 as printed (`faltingsNoether_theorem6_riemann`)
  with the λ-lines concrete and `hlam1`, `hlam2` discharged; the Mumford input `M` is now an input
  for the concrete lines;
* **`faltingsElliptic_theorem7b_lambda`**: Theorem 7(b) (`faltingsElliptic_theorem7b_genusOne`) with
  `lam1 = λ(RΓ(ω̂))` and `hlam1` discharged.

Remaining for Theorem 7(b) at this line: `Ar.metric`, i.e. `ν_w(vol) = ‖frame‖_{L²}` for the image
`frame ∈ Γ(X_w, Ω¹)` of the generic generator (T1-N at `g = 1`: the H¹ trace of A06 and the
identification of the Theorem-1 metric with the L² metric).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Theta
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Faltings.Lambda ArithCoh.Faltings.Lambda.RGamma
open ArithCoh.SerreLambda ArithCoh.Archimedean.ComplexPointInsertion
open scoped Real

namespace ArithCoh.Faltings.Noether

local instance faltingsTheorem6LambdaTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsTheorem6LambdaCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsTheorem6LambdaT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

section Canonical

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- The λ-line `λ(RΓ(X, O(D)))` at the canonical choices (`P`, `A = μ_Ar`, `ν0` of M5d). -/
def faltingsCanonicalLambdaLine (D : RR.Divisor X.C₀) : ArithCoh.Parshin.MetrizedFractionalLine K :=
  actualRRGreenLambdaLine X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
    (faltingsCanonicalA X) X.connected (faltingsCanonicalNu0 X)
    (fun _ c x => faltingsLambdaNu0_smul _ _ _ _ _ _ _ c x)
    (fun _ x hx => faltingsLambdaNu0_pos _ _ _ _ _ _ _ x hx) D

/-- **`λ₁ = λ(RΓ(X, ω̂))`** with the Theorem-1 metric. -/
def faltingsCanonicalLambdaOmega : ArithCoh.Parshin.MetrizedFractionalLine K :=
  faltingsCanonicalLambdaLine X (faltingsCanonicalOmegaHat X)

/-- **`λ₂ = λ(RΓ(X, ω̂^{⊗2}))`** with the Theorem-1 metric. -/
def faltingsCanonicalLambdaOmega2 : ArithCoh.Parshin.MetrizedFractionalLine K :=
  faltingsCanonicalLambdaLine X (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X)

end Canonical

/-- The canonical normalization with the λ-fields filled in by the built λ-lines. -/
def faltingsCanonicalLambdaNormalization (g : ℕ)
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ) :
    FaltingsModuliNormalization g :=
  faltingsCanonicalNormalization g detNorm (fun _ _ _ X => faltingsCanonicalLambdaOmega X)
    (fun _ _ _ X => faltingsCanonicalLambdaOmega2 X)

section Degrees

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- The canonical λ-line has degree `χ(D)` for every normalization with the canonical
`P`, `A`, `ν0` (any `detNorm` and λ-fields). -/
theorem faltingsCanonicalLambdaLine_degree {g : ℕ}
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K) (D : RR.Divisor X.C₀) :
    (faltingsCanonicalLambdaLine X D).degree =
      faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X D :=
  actualRRGreenLambdaLine_degree X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
    (faltingsCanonicalA X) X.connected (faltingsCanonicalNu0 X) _ _ D

/-- **N11, first degree**: `deg λ₁ = χ(ω̂)`. -/
theorem faltingsCanonicalLambdaOmega_degree {g : ℕ}
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K) :
    (faltingsCanonicalLambdaOmega X).degree =
      faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X
        (faltingsCanonicalOmegaHat X) :=
  faltingsCanonicalLambdaLine_degree X detNorm lamΩ lamΩ2 _

/-- **N11, second degree**: `deg λ₂ = χ(ω̂ + ω̂)`. -/
theorem faltingsCanonicalLambdaOmega2_degree {g : ℕ}
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K) :
    (faltingsCanonicalLambdaOmega2 X).degree =
      faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X
        (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X) :=
  faltingsCanonicalLambdaLine_degree X detNorm lamΩ lamΩ2 _

end Degrees

set_option maxHeartbeats 1000000 in
/-- **Faltings, Theorem 6 (p.412), as printed, with the λ-lines built** (`hlam1`, `hlam2`
discharged). `λ₁ = λ(RΓ(ω̂))`, `λ₂ = λ(RΓ(2ω̂))` with the Theorem-1 metrics; the normalization
carries the same lines. Remaining inputs: `hmod` (d8), GAGA in degree one, the two M5ce-close
Props, and a Mumford input `M` (d4) for these two lines. -/
theorem faltingsNoether_theorem6_lambda {g : ℕ}
    (hmod : FaltingsModuliInput g (faltingsCanonicalLambdaNormalization g
      (fun _ _ _ X w => faltingsCanonicalDetNorm X g w))) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliMinimal (faltingsCanonicalLambdaNormalization g
        (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X →
      ArakelovOmegaMetric.genus X.C = g →
      (∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) →
      ArakelovOmegaRelGreenAdmissible X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
        (frrCanonicalEOmega X.C X.regular X.dim) →
      ArakelovOmegaRelGreenContinuous X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
        (frrCanonicalEOmega X.C X.regular X.dim) →
      ∀ (mumfordScalar : K)
        (_M : FaltingsMumfordInput X.C₀ (faltingsCanonicalLambdaOmega X)
          (faltingsCanonicalLambdaOmega2 X) mumfordScalar),
        (faltingsModuliChi (faltingsCanonicalLambdaNormalization g
            (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X
            (faltingsCanonicalOmegaHat X) =
          (1 / 12 : ℝ) *
            ((faltingsModuliPairing (faltingsCanonicalLambdaNormalization g
                (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X).pair
                (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
              ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (faltingsModuliDelta (faltingsCanonicalLambdaNormalization g
                    (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X w + c)))) ∧
        ∀ (w : InfinitePlace K) (Pt : Fin g → ComplexRationalPoint X.C₀ w.embedding)
          (Q : ComplexRationalPoint X.C₀ w.embedding),
          FaltingsDeltaGeneral X.C₀ w.embedding g (faltingsCanonicalThetaNorm X g w)
            (faltingsCanonicalDetNorm X g w) Pt Q →
          faltingsCanonicalThetaNorm X g w Pt Q =
            Real.exp (-faltingsModuliDelta (faltingsCanonicalLambdaNormalization g
                (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X w / 8) *
              faltingsDeltaRatio X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
                (faltingsCanonicalA X w) (X.connected w) g (faltingsCanonicalDetNorm X g w) Pt Q := by
  obtain ⟨c, hc⟩ := faltingsNoether_theorem6_riemann
    (fun _ _ _ X => faltingsCanonicalLambdaOmega X)
    (fun _ _ _ X => faltingsCanonicalLambdaOmega2 X) hmod
  refine ⟨c, fun K _ _ X hmin hgen hGaga hG hGc mumfordScalar M => ?_⟩
  exact hc K X hmin hgen hGaga hG hGc _ _ mumfordScalar M
    (faltingsCanonicalLambdaOmega_degree X _ _ _)
    (faltingsCanonicalLambdaOmega2_degree X _ _ _)

end ArithCoh.Faltings.Noether

namespace ArithCoh.Faltings.Elliptic

open ArithCoh.Faltings.Noether

variable {K : Type} [Field K] [NumberField K]

local instance faltingsEllipticTheorem7bLambdaTopology {C : ProjectiveFlatRelativeCurve K}
    (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding

/-- **Theorem 7(b) (p. 419) with `λ₁ = λ(RΓ(ω̂))` built and `hlam1` discharged.** For `A = μ_Ar`
and genus one at every infinite place, `χ(ω̂) = (1/12)(Σᶠ_v δ_v + Σ_w ε_w (-log((2π)¹² ‖Δ‖(τ_w))))`.
Remaining inputs: `M` (N02 at `g = 1`, N04, for this line) and `Ar` (the Deligne section and
`Ar.metric`, T1-N at `g = 1`, for this line). -/
theorem faltingsElliptic_theorem7b_lambda (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
      w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C.toProjectiveFlatRelativeCurve w.embedding
        (complexLine C.toProjectiveFlatRelativeCurve w.embedding
          (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (omegaHat : RR.Divisor C.toProjectiveFlatRelativeCurve)
    (hg : ∀ w : InfinitePlace K,
      complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve w.embedding hSmooth = 1)
    (M : FaltingsEllipticMumfordInput C.toProjectiveFlatRelativeCurve
      (actualRRGreenLambdaLine C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P
        (fun w => faltingsEllipticGenusOneDensity hGI w.embedding (hg w))
        (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
          hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat))
    (Ar : ∀ w : InfinitePlace K, FaltingsEllipticArchimedeanInput
      (actualRRGreenLambdaLine C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P
        (fun w => faltingsEllipticGenusOneDensity hGI w.embedding (hg w))
        (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
          hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat) M.s w (P w)
      (faltingsEllipticGenusOneUniformization hGI w.embedding (hg w))) :
    actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P
        (fun w => faltingsEllipticGenusOneDensity hGI w.embedding (hg w))
        (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
          hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K),
            faltingsNoetherFiniteDelta C.toProjectiveFlatRelativeCurve v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 *
            faltingsEllipticDeltaNorm
              (faltingsEllipticGenusOneUniformization hGI w.embedding (hg w)).τ)) :=
  faltingsElliptic_theorem7b_genusOne C hregular hdim hSmooth P ν0 hν0Hom hν0Pos hGI omegaHat hg
    _ M Ar (actualRRGreenLambdaLine_degree _ _ _ _ _ _ _ _ _ _ omegaHat)

end ArithCoh.Faltings.Elliptic

#print axioms ArithCoh.Faltings.Noether.faltingsCanonicalLambdaOmega_degree
#print axioms ArithCoh.Faltings.Noether.faltingsCanonicalLambdaOmega2_degree
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_theorem6_lambda
#print axioms ArithCoh.Faltings.Elliptic.faltingsElliptic_theorem7b_lambda
