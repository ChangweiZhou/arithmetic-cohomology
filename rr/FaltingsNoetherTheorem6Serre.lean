import FaltingsRRM5ceClosed
import FaltingsLambdaNu0Canonical
import FaltingsLambdaNu0Shift
import FaltingsTheorem7bFinal

/-! # Theorem 6 (Noether's formula, p.412) at Faltings' metric on `λ(O)` (`…_serre`)

**User decision (THETA_PACKAGE_PLAN follow-up 43):** the canonical metric on `λ(O)` is
Faltings' residue-Serre one, `faltingsLambdaNu0Canonical = π^{h¹} · faltingsLambdaNu0`
(rr/FaltingsLambdaNu0Canonical.lean; `= faltingsLambdaNu0Serre = π · faltingsLambdaNu0` at
`h¹ = 1`, bridge `faltingsLambdaNu0Canonical_eq_serre`). Existing statements are unchanged; this
file re-derives the Theorem 6 chain at the corrected metric under new names.

## Canonical choices at the corrected metric
* `faltingsCanonicalNu0Serre X w` (`= π^{h¹(X_w,O)} · faltingsCanonicalNu0 X w`, `_eq`);
* `faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2` (only `ν0` differs from
  `faltingsCanonicalNormalization`);
* `faltingsCanonicalLambdaLineSerre`, `…OmegaSerre`, `…Omega2Serre` (the λ-lines `λ(RΓ(ω̂))`,
  `λ(RΓ(2ω̂))` with the corrected metric), `faltingsCanonicalLambdaNormalizationSerre`.

## Theorem 6
* `faltingsNoether_theorem6_printed_serre` (= `faltingsNoether_theorem6_printed` at the corrected
  metric; same hypotheses with `hmod` for the corrected normalization);
* **`faltingsTheorem3_canonical_serre`**: Theorem 3 (RR) at the canonical choices,
  `χ(D) = ((D,D) − (D,ω̂))/2 + χ(O)` (hypotheses: genus `g ≥ 1`, GAGA in degree one);
* **`faltingsNoether_theorem6_lambda_closed_serre`** (= `faltingsNoether_theorem6_lambda_closed`
  at the corrected metric: remaining inputs `hmod` (d8 for this normalization), GAGA in degree
  one, a Mumford input for the corrected λ-lines).

## The shift (the form is unchanged; the constant moves by `12 g log π`)
* `faltingsModuliChi_serre_eq`: `χ_Serre(D) = χ(D) − Σ_w ε_w h¹(X_w,O) log π` for every `D`
  (from `actualRRGreenHaarChi_const_mul_nu0`); `faltingsModuliChi_serre_eq_genus`: under genus
  `g` and GAGA, `χ_Serre(D) = χ(D) − [K:ℚ]·g·log π`.
* The pairing, `δ(X_w)`, minimality and `ω̂` do not depend on `ν0` (`…_serre_eq`, `Iff.rfl`).
* `faltingsNoether_theorem6_serre_shift`: Theorem 6's formula for `χ` with constant `c` is
  equivalent-in-form to the formula for `χ_Serre` with constant `c − 12·g·log π`.
* `faltingsNoether_theorem6_lambda_closed_serre_shift`: from the hypotheses of the existing
  `faltingsNoether_theorem6_lambda_closed` (its `hmod`, its Mumford input) the corrected
  `χ_Serre(ω̂)` satisfies Noether's formula with constant `c − 12·g·log π`.

So Faltings' constant `a(g)` of Theorem 6 at his normalisation is the constant of the existing
theorem minus `12·g·log π` (equivalently: `χ` drops by `g·log π` per place, weighted by `ε_w`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Theta
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Faltings.Lambda ArithCoh.Faltings.Lambda.RGamma
open ArithCoh.SerreLambda ArithCoh.Archimedean.ComplexPointInsertion
open scoped Real

namespace ArithCoh.Faltings.Noether

local instance faltingsTheorem6SerreTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsTheorem6SerreCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsTheorem6SerreT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

/-- **Bridge**: at the canonical unit metric and `h¹(X_σ, O) = 1`, the canonical metric is the
`faltingsLambdaNu0Serre` of Theorem 7(b) (rr/FaltingsTheorem7bFinal.lean). -/
theorem faltingsLambdaNu0Canonical_eq_serre {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X] (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hGI : GeometricallyIrreducible (genericFibreMap C))
    (h1 : finrank ℂ (FaltingsLambdaUnitH C σ 1) = 1) :
    faltingsLambdaNu0Canonical C σ hSmooth P A (complexFibreCanonicalUnitMetric C σ hSmooth) hGI =
      ArithCoh.Faltings.Elliptic.faltingsLambdaNu0Serre (C := C) (σ := σ) (hSmooth := hSmooth)
        (P := P) (A := A) (hGI := hGI) := by
  funext x
  rw [faltingsLambdaNu0Canonical_apply_of_h1_eq_one C σ hSmooth P A _ hGI h1]
  rfl

section Canonical

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **`ν0` at Faltings' normalisation** on `λ(O)` of `X_w` (the canonical one). -/
def faltingsCanonicalNu0Serre (w : InfinitePlace K) :
    pointLambda X.C₀ w.embedding (complexLine X.C₀ w.embedding
      (SheafOfModules.unit X.C.X.ringCatSheaf)) → ℝ :=
  faltingsLambdaNu0Canonical X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
    (faltingsCanonicalA X w) (faltingsCanonicalH X w) X.geomIrred

theorem faltingsCanonicalNu0Serre_smul (w : InfinitePlace K) (c : ℂ) x :
    faltingsCanonicalNu0Serre X w (c • x) = ‖c‖ * faltingsCanonicalNu0Serre X w x :=
  faltingsLambdaNu0Canonical_smul _ _ _ _ _ _ _ c x

theorem faltingsCanonicalNu0Serre_pos (w : InfinitePlace K) x (hx : x ≠ 0) :
    0 < faltingsCanonicalNu0Serre X w x :=
  faltingsLambdaNu0Canonical_pos _ _ _ _ _ _ _ x hx

/-- The corrected `ν0` is `π^{h¹(X_w, O)}` times the old canonical `ν0`. -/
theorem faltingsCanonicalNu0Serre_eq (w : InfinitePlace K) x :
    faltingsCanonicalNu0Serre X w x =
      faltingsLambdaNu0SerreFactor X.C₀ w.embedding * faltingsCanonicalNu0 X w x := rfl

/-- Under genus `g` and GAGA in degree one, `h¹(X_w, O) = g` at every place. -/
theorem faltingsCanonical_h1_eq_genus {g : ℕ} (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth)
    (w : InfinitePlace K) : finrank ℂ (FaltingsLambdaUnitH X.C₀ w.embedding 1) = g := by
  have h1 := arakelovGagaH1UnitFinrank_of_bijective X.C w.embedding X.smooth (hGaga w)
  unfold ArakelovGagaH1UnitFinrank at h1
  rw [arakelovDolbeaultH1_finrank_eq_genus] at h1
  exact h1.trans (faltingsCanonical_analyticGenus_eq X hgen hGaga w)

end Canonical

/-- **The canonical normalization at Faltings' metric**: `faltingsCanonicalNormalization` with
`ν0 := faltingsCanonicalNu0Serre`. -/
def faltingsCanonicalNormalizationSerre (g : ℕ)
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K) :
    FaltingsModuliNormalization g where
  P _ _ _ X := faltingsCanonicalP X
  A _ _ _ X := faltingsCanonicalA X
  ν0 _ _ _ X := faltingsCanonicalNu0Serre X
  ν0_hom _ _ _ X w c x := faltingsCanonicalNu0Serre_smul X w c x
  ν0_pos _ _ _ X w x hx := faltingsCanonicalNu0Serre_pos X w x hx
  omegaHat _ _ _ X := faltingsCanonicalOmegaHat X
  eOmegaHat _ _ _ X := faltingsCanonicalEOmegaHat X
  thetaNorm _ _ _ X w := faltingsCanonicalThetaNorm X g w
  detNorm := detNorm
  lambdaOmega := lamΩ
  lambdaOmega2 := lamΩ2

section Lines

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- `λ(RΓ(X, O(D)))` with the Theorem-1 metric built from Faltings' `ν0`. -/
def faltingsCanonicalLambdaLineSerre (D : RR.Divisor X.C₀) :
    ArithCoh.Parshin.MetrizedFractionalLine K :=
  actualRRGreenLambdaLine X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
    (faltingsCanonicalA X) X.connected (faltingsCanonicalNu0Serre X)
    (fun w c x => faltingsCanonicalNu0Serre_smul X w c x)
    (fun w x hx => faltingsCanonicalNu0Serre_pos X w x hx) D

/-- `λ₁ = λ(RΓ(X, ω̂))` at Faltings' metric. -/
def faltingsCanonicalLambdaOmegaSerre : ArithCoh.Parshin.MetrizedFractionalLine K :=
  faltingsCanonicalLambdaLineSerre X (faltingsCanonicalOmegaHat X)

/-- `λ₂ = λ(RΓ(X, ω̂^{⊗2}))` at Faltings' metric. -/
def faltingsCanonicalLambdaOmega2Serre : ArithCoh.Parshin.MetrizedFractionalLine K :=
  faltingsCanonicalLambdaLineSerre X (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X)

theorem faltingsCanonicalLambdaLineSerre_degree {g : ℕ}
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K) (D : RR.Divisor X.C₀) :
    (faltingsCanonicalLambdaLineSerre X D).degree =
      faltingsModuliChi (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X D :=
  actualRRGreenLambdaLine_degree X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
    (faltingsCanonicalA X) X.connected (faltingsCanonicalNu0Serre X) _ _ D

end Lines

/-- The corrected normalization with the corrected λ-lines. -/
def faltingsCanonicalLambdaNormalizationSerre (g : ℕ)
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ) :
    FaltingsModuliNormalization g :=
  faltingsCanonicalNormalizationSerre g detNorm
    (fun _ _ _ X => faltingsCanonicalLambdaOmegaSerre X)
    (fun _ _ _ X => faltingsCanonicalLambdaOmega2Serre X)

/-! ### Theorem 6 at the corrected metric -/

set_option maxHeartbeats 1000000 in
/-- **Faltings, Theorem 6 (p.412), as printed, at Faltings' metric on `λ(O)`**:
`faltingsNoether_theorem6_printed` with `ν0 := faltingsCanonicalNu0Serre`. Same inputs (`hmod`
now for the corrected normalization). -/
theorem faltingsNoether_theorem6_printed_serre {g : ℕ}
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K)
    (hmod : FaltingsModuliInput g (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2)) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliMinimal (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X →
      ArakelovOmegaMetric.genus X.C = g →
      (∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) →
      ArakelovOmegaRelGreenAdmissible X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
        (frrCanonicalEOmega X.C X.regular X.dim) →
      ArakelovOmegaRelGreenContinuous X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
        (frrCanonicalEOmega X.C X.regular X.dim) →
      ∀ (lam1 lam2 : ArithCoh.Parshin.MetrizedFractionalLine K) (mumfordScalar : K)
        (_M : FaltingsMumfordInput X.C₀ lam1 lam2 mumfordScalar),
        lam1.degree = faltingsModuliChi (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X
          (faltingsCanonicalOmegaHat X) →
        lam2.degree = faltingsModuliChi (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X
          (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X) →
        faltingsModuliChi (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X
            (faltingsCanonicalOmegaHat X) =
          (1 / 12 : ℝ) *
            ((faltingsModuliPairing (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X).pair
                (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
              ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (faltingsModuliDelta (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2)
                    X w + c))) := by
  obtain ⟨c, hc⟩ := hmod.arch_defect
  refine ⟨c, ?_⟩
  intro K _ _ X _hmin hgen hGaga hG hGc lam1 lam2 mumfordScalar M hlam1 hlam2
  have hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth :=
    faltingsCanonical_analyticGenus_pos X (le_trans (by norm_num) hmod.two_le) hgen hGaga
  have hA := faltingsCanonicalA_eq X hg
  rw [hA] at hG hGc
  have hκ := actualRRLineBundleCanonicalPairing_eq_pair_muAr X.C X.regular X.dim X.smooth
    (faltingsCanonicalP X) (faltingsCanonicalOmegaRel X) (frrCanonicalEOmega X.C X.regular X.dim)
    X.geomIrred hg (fun w => arakelovGreenBergmanIdentity_holds X.C w.embedding X.smooth _ _ _)
    (fun w => arakelovGagaH1UnitFinrank_of_bijective X.C w.embedding X.smooth (hGaga w)) hG hGc
  rw [← hA] at hκ
  have h6 := faltingsNoether_theorem6_core X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
    (faltingsCanonicalA X) (faltingsCanonicalNu0Serre X)
    (fun w c x => faltingsCanonicalNu0Serre_smul X w c x)
    (fun w x hx => faltingsCanonicalNu0Serre_pos X w x hx) X.geomIrred
    (faltingsCanonicalOmegaRel X) (frrCanonicalEOmega X.C X.regular X.dim)
    (faltingsCanonicalOmegaHat X) hκ lam1 lam2 mumfordScalar M hlam1 hlam2
  have hsum := hc K X (faltingsModuliHasGenus_of_genus X _ hgen) lam1 lam2 mumfordScalar M
    hlam1 hlam2
  have hdef : ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * mumfordNormDefect M w := rfl
  rw [hdef, hsum] at h6
  exact h6

set_option maxHeartbeats 1000000 in
/-- **Faltings, Theorem 6 (p.412), closed form, at Faltings' metric on `λ(O)`**:
`faltingsNoether_theorem6_lambda_closed` with `ν0 := faltingsCanonicalNu0Serre` and the λ-lines
`λ(RΓ(ω̂))`, `λ(RΓ(2ω̂))` carrying the corrected metric. Remaining inputs: `hmod` (d8 for the
corrected normalization), GAGA in degree one at every place, a Mumford input `M` (d4) for the
corrected lines; `δ(X_w)` satisfies the p.402 formula at every general configuration. -/
theorem faltingsNoether_theorem6_lambda_closed_serre {g : ℕ}
    (hmod : FaltingsModuliInput g (faltingsCanonicalLambdaNormalizationSerre g
      (fun _ _ _ X w => faltingsCanonicalDetNorm X g w))) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliMinimal (faltingsCanonicalLambdaNormalizationSerre g
        (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X →
      ArakelovOmegaMetric.genus X.C = g →
      (∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) →
      ∀ (mumfordScalar : K)
        (_M : FaltingsMumfordInput X.C₀ (faltingsCanonicalLambdaOmegaSerre X)
          (faltingsCanonicalLambdaOmega2Serre X) mumfordScalar),
        (faltingsModuliChi (faltingsCanonicalLambdaNormalizationSerre g
            (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X
            (faltingsCanonicalOmegaHat X) =
          (1 / 12 : ℝ) *
            ((faltingsModuliPairing (faltingsCanonicalLambdaNormalizationSerre g
                (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X).pair
                (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
              ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (faltingsModuliDelta (faltingsCanonicalLambdaNormalizationSerre g
                    (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X w + c)))) ∧
        ∀ (w : InfinitePlace K) (Pt : Fin g → ComplexRationalPoint X.C₀ w.embedding)
          (Q : ComplexRationalPoint X.C₀ w.embedding),
          FaltingsDeltaGeneral X.C₀ w.embedding g (faltingsCanonicalThetaNorm X g w)
            (faltingsCanonicalDetNorm X g w) Pt Q →
          faltingsCanonicalThetaNorm X g w Pt Q =
            Real.exp (-faltingsModuliDelta (faltingsCanonicalLambdaNormalizationSerre g
                (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X w / 8) *
              faltingsDeltaRatio X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
                (faltingsCanonicalA X w) (X.connected w) g (faltingsCanonicalDetNorm X g w) Pt Q := by
  obtain ⟨c, hc⟩ := faltingsNoether_theorem6_printed_serre
    (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)
    (fun _ _ _ X => faltingsCanonicalLambdaOmegaSerre X)
    (fun _ _ _ X => faltingsCanonicalLambdaOmega2Serre X) hmod
  refine ⟨c, fun K _ _ X hmin hgen hGaga mumfordScalar M => ?_⟩
  have hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth :=
    faltingsCanonical_analyticGenus_pos X (le_trans (by norm_num) hmod.two_le) hgen hGaga
  have hGc := arakelovOmegaRelGreenContinuous_holds X.C X.regular X.dim X.smooth
    (faltingsCanonicalP X) (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
    (frrCanonicalEOmega X.C X.regular X.dim)
  have hG : ArakelovOmegaRelGreenAdmissible X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
      (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
      (frrCanonicalEOmega X.C X.regular X.dim) := by
    apply arakelovOmegaRelGreenAdmissible_holds
    intro w hne
    rw [faltingsCanonicalA_eq X hg]
    exact arakelovArakelovArea_real_univ X.C w.embedding X.smooth (faltingsCanonicalP X w)
      (complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred X.C₀ w.embedding X.smooth
        X.geomIrred (hg w))
  have hRC := faltingsCanonicalThetaClassical_holds X (le_trans (by norm_num) hmod.two_le) hgen
    hGaga
  refine ⟨hc K X hmin hgen hGaga hG hGc _ _ mumfordScalar M
    (faltingsCanonicalLambdaLineSerre_degree X _ _ _ _)
    (faltingsCanonicalLambdaLineSerre_degree X _ _ _ _), fun w Pt Q hgenl => ?_⟩
  exact faltingsDelta_formula (faltingsCanonicalDeltaSpec X g w (hg w) (hRC w)
    (faltingsCanonicalThetaVanishing_holds X w (hRC w))) Pt Q hgenl

set_option maxHeartbeats 1000000 in
/-- **Faltings, Theorem 3 (Riemann–Roch, p.403), at the canonical choices and Faltings' metric.**
For `X` of genus `g ≥ 1` with GAGA in degree one at every place, at `A = μ_Ar` and with
`ω̂ = K̂` (M5ce): `χ(D) = ((D, D) − (D, ω̂))/2 + χ(O)` for every Arakelov divisor `D`
(`χ = deg λ(RΓ(O(D)))` with the Theorem-1/fold metric built from `faltingsCanonicalNu0Serre`).
This is `RR.riemannRoch` with `κ_ω = (·, ω̂)` (`actualRRLineBundleCanonicalPairing_eq_pair_muAr`,
its two Green Props closed in rr/FaltingsRRM5ceClosed.lean). The form does not depend on `ν0`
(both `χ(D)` and `χ(O)` shift by the same constant, `faltingsModuliChi_serre_eq`). -/
theorem faltingsTheorem3_canonical_serre {g : ℕ} (hg1 : 1 ≤ g)
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K)
    {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth)
    (D : RR.Divisor X.C₀) :
    faltingsModuliChi (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X D =
      ((faltingsModuliPairing (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X).pair
          D D -
        (faltingsModuliPairing (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X).pair
          D (faltingsCanonicalOmegaHat X)) / 2 +
      faltingsModuliChi (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X 0 := by
  have hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth :=
    faltingsCanonical_analyticGenus_pos X hg1 hgen hGaga
  have hGc := arakelovOmegaRelGreenContinuous_holds X.C X.regular X.dim X.smooth
    (faltingsCanonicalP X) (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
    (frrCanonicalEOmega X.C X.regular X.dim)
  have hG : ArakelovOmegaRelGreenAdmissible X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
      (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
      (frrCanonicalEOmega X.C X.regular X.dim) := by
    apply arakelovOmegaRelGreenAdmissible_holds
    intro w hne
    rw [faltingsCanonicalA_eq X hg]
    exact arakelovArakelovArea_real_univ X.C w.embedding X.smooth (faltingsCanonicalP X w)
      (complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred X.C₀ w.embedding X.smooth
        X.geomIrred (hg w))
  have hA := faltingsCanonicalA_eq X hg
  rw [hA] at hG hGc
  have hκ := actualRRLineBundleCanonicalPairing_eq_pair_muAr X.C X.regular X.dim X.smooth
    (faltingsCanonicalP X) (faltingsCanonicalOmegaRel X) (frrCanonicalEOmega X.C X.regular X.dim)
    X.geomIrred hg (fun w => arakelovGreenBergmanIdentity_holds X.C w.embedding X.smooth _ _ _)
    (fun w => arakelovGagaH1UnitFinrank_of_bijective X.C w.embedding X.smooth (hGaga w)) hG hGc
  rw [← hA] at hκ
  have rr := RR.riemannRoch X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
    (faltingsCanonicalA X) (faltingsCanonicalNu0Serre X)
    (fun w c x => faltingsCanonicalNu0Serre_smul X w c x)
    (fun w x hx => faltingsCanonicalNu0Serre_pos X w x hx)
    (faltingsCanonicalOmegaRel X) (frrCanonicalEOmega X.C X.regular X.dim) X.geomIrred D
  rw [hκ D] at rr
  unfold faltingsModuliChi faltingsModuliPairing
  exact rr

/-! ### The shift: `χ_Serre = χ − Σ_w ε_w g log π`; Theorem 6's constant moves by `12 g log π` -/

section Shift

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K) {g : ℕ}
  (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
  (lamΩ lamΩ2 lamΩ' lamΩ2' : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
    ArithCoh.Parshin.MetrizedFractionalLine K)

/-- The Arakelov pairing does not depend on `ν0`. -/
theorem faltingsModuliPairing_serre_eq :
    faltingsModuliPairing (faltingsCanonicalNormalizationSerre g detNorm lamΩ' lamΩ2') X =
      faltingsModuliPairing (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X := rfl

/-- `δ(X_w)` does not depend on `ν0`. -/
theorem faltingsModuliDelta_serre_eq (w : InfinitePlace K) :
    faltingsModuliDelta (faltingsCanonicalNormalizationSerre g detNorm lamΩ' lamΩ2') X w =
      faltingsModuliDelta (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X w := rfl

/-- Minimality does not depend on `ν0`. -/
theorem faltingsModuliMinimal_serre_iff :
    FaltingsModuliMinimal (faltingsCanonicalNormalizationSerre g detNorm lamΩ' lamΩ2') X ↔
      FaltingsModuliMinimal (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X := Iff.rfl

set_option maxHeartbeats 1000000 in
/-- **The shift of `χ`** (every divisor): `χ_Serre(D) = χ(D) − Σ_w ε_w · h¹(X_w, O) · log π`. -/
theorem faltingsModuliChi_serre_eq (D : RR.Divisor X.C₀) :
    faltingsModuliChi (faltingsCanonicalNormalizationSerre g detNorm lamΩ' lamΩ2') X D =
      faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X D -
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ((finrank ℂ (FaltingsLambdaUnitH X.C₀ w.embedding 1) : ℝ) * Real.log π) := by
  have h := actualRRGreenHaarChi_const_mul_nu0 X.C X.regular X.dim X.smooth
    (faltingsCanonicalP X) (faltingsCanonicalA X) (faltingsCanonicalNu0 X)
    (faltingsCanonicalNu0Serre X)
    (fun w c x => faltingsLambdaNu0_smul _ _ _ _ _ _ _ c x)
    (fun w x hx => faltingsLambdaNu0_pos _ _ _ _ _ _ _ x hx)
    (fun w c x => faltingsCanonicalNu0Serre_smul X w c x)
    (fun w x hx => faltingsCanonicalNu0Serre_pos X w x hx)
    (faltingsCanonicalOmegaRel X) (frrCanonicalEOmega X.C X.regular X.dim) X.geomIrred
    (fun w => faltingsLambdaNu0SerreFactor X.C₀ w.embedding)
    (fun w => faltingsLambdaNu0SerreFactor_pos X.C₀ w.embedding)
    (fun w x => faltingsCanonicalNu0Serre_eq X w x) D
  have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) *
      Real.log (faltingsLambdaNu0SerreFactor X.C₀ w.embedding) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ((finrank ℂ (FaltingsLambdaUnitH X.C₀ w.embedding 1) : ℝ) * Real.log π) :=
    Finset.sum_congr rfl fun w _ => by rw [faltingsLambdaNu0SerreFactor_log]
  rw [hsum] at h
  unfold faltingsModuliChi
  exact h

/-- **The shift of `χ` at genus `g`** (GAGA in degree one):
`χ_Serre(D) = χ(D) − [K:ℚ] · g · log π`. -/
theorem faltingsModuliChi_serre_eq_genus (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth)
    (D : RR.Divisor X.C₀) :
    faltingsModuliChi (faltingsCanonicalNormalizationSerre g detNorm lamΩ' lamΩ2') X D =
      faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X D -
        (finrank ℚ K : ℝ) * ((g : ℝ) * Real.log π) := by
  rw [faltingsModuliChi_serre_eq X detNorm lamΩ lamΩ2 lamΩ' lamΩ2' D]
  congr 1
  simp_rw [faltingsCanonical_h1_eq_genus X hgen hGaga]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

/-- **Theorem 6: the form is unchanged, the constant moves by `12 g log π`.** If Noether's formula
holds for `χ` (old `ν0`) with constant `c`, it holds for `χ_Serre` (Faltings' `ν0`) with constant
`c − 12 · g · log π`; pairing and `δ(X_w)` are the same. -/
theorem faltingsNoether_theorem6_serre_shift (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) (c : ℝ)
    (h6 : faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X
        (faltingsCanonicalOmegaHat X) =
      (1 / 12 : ℝ) *
        ((faltingsModuliPairing (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X).pair
            (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
          ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
            ∑ w : InfinitePlace K, (w.mult : ℝ) *
              (faltingsModuliDelta (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X w +
                c)))) :
    faltingsModuliChi (faltingsCanonicalNormalizationSerre g detNorm lamΩ' lamΩ2') X
        (faltingsCanonicalOmegaHat X) =
      (1 / 12 : ℝ) *
        ((faltingsModuliPairing (faltingsCanonicalNormalizationSerre g detNorm lamΩ' lamΩ2') X).pair
            (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
          ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
            ∑ w : InfinitePlace K, (w.mult : ℝ) *
              (faltingsModuliDelta (faltingsCanonicalNormalizationSerre g detNorm lamΩ' lamΩ2') X w +
                (c - 12 * (g : ℝ) * Real.log π)))) := by
  rw [faltingsModuliChi_serre_eq_genus X detNorm lamΩ lamΩ2 lamΩ' lamΩ2' hgen hGaga, h6,
    faltingsModuliPairing_serre_eq X detNorm lamΩ lamΩ2 lamΩ' lamΩ2']
  simp_rw [faltingsModuliDelta_serre_eq X detNorm lamΩ lamΩ2 lamΩ' lamΩ2']
  have hs : ∑ w : InfinitePlace K, (w.mult : ℝ) *
      (faltingsModuliDelta (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X w +
        (c - 12 * (g : ℝ) * Real.log π)) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (faltingsModuliDelta (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X w + c) -
      (∑ w : InfinitePlace K, (w.mult : ℝ)) * (12 * (g : ℝ) * Real.log π) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hs, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  ring

end Shift

set_option maxHeartbeats 1000000 in
/-- **Theorem 6 closed, transported to Faltings' metric with the EXISTING inputs.** Under the
hypotheses of `faltingsNoether_theorem6_lambda_closed` (its `hmod`, Mumford input for its
λ-lines), the corrected `χ_Serre(ω̂)` satisfies Noether's formula; the constant is that of
`faltingsNoether_theorem6_lambda_closed` minus `12·g·log π`. -/
theorem faltingsNoether_theorem6_lambda_closed_serre_shift {g : ℕ}
    (hmod : FaltingsModuliInput g (faltingsCanonicalLambdaNormalization g
      (fun _ _ _ X w => faltingsCanonicalDetNorm X g w))) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliMinimal (faltingsCanonicalLambdaNormalizationSerre g
        (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X →
      ArakelovOmegaMetric.genus X.C = g →
      (∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) →
      ∀ (mumfordScalar : K)
        (_M : FaltingsMumfordInput X.C₀ (faltingsCanonicalLambdaOmega X)
          (faltingsCanonicalLambdaOmega2 X) mumfordScalar),
        faltingsModuliChi (faltingsCanonicalLambdaNormalizationSerre g
            (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X
            (faltingsCanonicalOmegaHat X) =
          (1 / 12 : ℝ) *
            ((faltingsModuliPairing (faltingsCanonicalLambdaNormalizationSerre g
                (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X).pair
                (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
              ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (faltingsModuliDelta (faltingsCanonicalLambdaNormalizationSerre g
                    (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)) X w + c))) := by
  obtain ⟨c, hc⟩ := faltingsNoether_theorem6_lambda_closed hmod
  refine ⟨c - 12 * (g : ℝ) * Real.log π, fun K _ _ X hmin hgen hGaga mumfordScalar M => ?_⟩
  exact faltingsNoether_theorem6_serre_shift X _ _ _ _ _ hgen hGaga c
    (hc K X hmin hgen hGaga mumfordScalar M).1

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Noether.faltingsLambdaNu0Canonical_eq_serre
#print axioms ArithCoh.Faltings.Noether.faltingsCanonical_h1_eq_genus
#print axioms ArithCoh.Faltings.Noether.faltingsCanonicalLambdaLineSerre_degree
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_theorem6_printed_serre
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_theorem6_lambda_closed_serre
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem3_canonical_serre
#print axioms ArithCoh.Faltings.Noether.faltingsModuliChi_serre_eq
#print axioms ArithCoh.Faltings.Noether.faltingsModuliChi_serre_eq_genus
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_theorem6_serre_shift
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_theorem6_lambda_closed_serre_shift
