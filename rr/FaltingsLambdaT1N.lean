import FaltingsNoetherTheorem6Lambda

/-! # T1-N at genus one: what `Ar.metric` and `volume_ge` actually require

## What is definitional

* At `λ(O)` the T1-N normalization is `faltingsLambdaNu0` **by definition**
  (rr/FaltingsLambdaNormalization.lean: unit section in `H⁰`, L²-orthonormal basis of `H¹` through
  the Dolbeault comparison; `faltingsLambdaNu0_eq_of_orthonormal`). Nothing is reproved here.
* `(actualRRGreenLambdaLine … D).logMetric w = log (actualRRGreenLambdaNorm … D w vol)` is `rfl`
  (`lambdaLine`), where `vol` is the generic volume element. So for Theorem 7(b) (`lam1 = λ(RΓ(ω̂))`,
  `faltingsElliptic_theorem7b_lambda`), `Ar.metric` is the statement `ν_{ω̂,w}(vol) = ‖frame‖_{L²}`.

## What is not definitional (no bridge in the tree)

`actualRRGreenLambdaNorm … ω̂ w` is the algebraic fold `actualRRFiniteSignedNorm` of `ν0` along the
prime support of the *arithmetic* divisor `ω̂` (horizontal insertions, vertical pullbacks, and the
factor `exp(−ω̂_w · χ_geom)`). The Theorem-1 system on `X_σ` (rr/FaltingsLambdaXSigmaGreen.lean,
`IsSystem` for `xSigmaInsertionData`), T1-ii (`XSigmaUnit.shiftIso`, rr/FaltingsLambdaT1ii*.lean) and
the analytic Serre duality (`complexFibreIntegratedH1EquivComplementaryDual`,
RequestProject/Archimedean/ComplexFibreAnalyticSerrePerfectPairing.lean) live on
`ComplexFibreAnalyticDivisor`s with MDol's `L(D)`, `Ω(D)`. No file relates the two (no
declaration mentions both `IsSystem` and `actualRR…`). Hence computing `ν_{ω̂,w}(vol)` from `ν0` via
`O(K) ≅ O` (T1-ii with `κ = ‖dz‖_Ar`) is not a short unfolding: it needs the bridge
"the algebraic fold at `D` equals the analytic system at `D ⊗_w ℂ`", which is not built.

## What is proved here

The frame of `FaltingsEllipticArchimedeanInput` is a *free* field (constrained only by
`frame = coeff • dz` and `section_eq`). Hence `metric` and `section_eq` together carry exactly one
real identity per place,

  `‖w(s)‖ · exp(lam1.logMetric w)¹² = ‖g₂³ − 27 g₃²‖(τ_w) · ‖dz‖_{L²}¹²`  (`FaltingsT1NNormIdentity`),

i.e. the λ₁^{⊗12}-norm of `s` is the L²-norm of the Weierstrass discriminant section:
* `FaltingsEllipticArchimedeanInput.ofNorm`: the identity builds `Ar` (frame `c • dz`,
  `c = (disc / w(s))^{1/12}`), so `metric` is discharged — the content moves into the identity;
* `FaltingsEllipticArchimedeanInput.normIdentity`: conversely every `Ar` with `‖frame‖_{L²} > 0`
  gives the identity (so this is no weakening);
* `faltingsElliptic_theorem7b_lambda_norm`: Theorem 7(b) with `lam1 = λ(RΓ(ω̂))`, `hlam1` discharged,
  and `Ar` replaced by the identity (with `ν0` arbitrary, in particular `faltingsLambdaNu0`).

`volume_ge` (rr/FaltingsR08Corollary.lean) is NOT discharged: `data w : FaltingsT2VolumeData` is a
free field whose `vol` is pinned only by `theorem1` (★) to the Theorem-1 data `φ, v` (for
`xSigmaT2Data`: `vol = (ν(D)|det b|)²·Leb`, `ν` the analytic system), whereas
`frrR08ActualH0Haar = ofReal (originalPointHaarDensity … (actualRRGreenLambdaNorm (n•D))) •
originalHRReferenceHaar`. The hypothesis `hmap` of `frrR08_volume_ge_of_map` therefore needs the same
missing bridge (fold at `n•D` = analytic system at `n•D ⊗_w ℂ`), plus the frame Jacobian of the
λ-density (and `H¹ = 0` for the H¹ factor of the density). -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module IsDedekindDomain
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.Lambda.RGamma
open scoped Real

namespace ArithCoh.Faltings.Elliptic

variable {K : Type} [Field K] [NumberField K]

section Generic

variable {C : ProjectiveFlatRelativeCurve K} {w : InfinitePlace K}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {A : ComplexFibreSmoothAreaDensity C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf)}

/-- The Weierstrass discriminant `g₂³ − 27 g₃²` of the lattice `⟨1, τ⟩` of a uniformization. -/
def faltingsT1NDisc (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A) : ℂ :=
  (ArithCoh.Deligne.FRR.frrTauPeriodPair ⟨U.τ, U.im_pos⟩).g₂ ^ 3 -
    27 * (ArithCoh.Deligne.FRR.frrTauPeriodPair ⟨U.τ, U.im_pos⟩).g₃ ^ 2

/-- **The single archimedean identity of Theorem 7(b) at `w`**: the `λ₁^{⊗12}`-norm of `s` equals the
L² norm of the discriminant section `(g₂³ − 27g₃²) dz^{⊗12}`. -/
def FaltingsT1NNormIdentity (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K) (s : K)
    (P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A)
    (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth) : Prop :=
  ‖w.embedding s‖ * Real.exp (lam1.logMetric w) ^ 12 =
    ‖faltingsT1NDisc U‖ * faltingsEllipticL2Norm P dz ^ 12

/-- The coefficient `c = (disc / w(s))^{1/12}` of the frame. -/
def faltingsT1NCoeff (s : K) (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A) : ℂ :=
  (faltingsT1NDisc U / w.embedding s) ^ (((12 : ℕ) : ℂ)⁻¹)

theorem faltingsT1NCoeff_pow (s : K)
    (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A) :
    faltingsT1NCoeff s U ^ 12 = faltingsT1NDisc U / w.embedding s :=
  Complex.cpow_nat_inv_pow _ (by norm_num)

theorem faltingsT1NCoeff_section {s : K} (hs : s ≠ 0)
    (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A) :
    w.embedding s * faltingsT1NCoeff s U ^ 12 = faltingsT1NDisc U := by
  rw [faltingsT1NCoeff_pow, mul_div_cancel₀ _ ((map_ne_zero _).2 hs)]

/-- **`Ar` from the norm identity** (`metric` discharged): frame `c • dz`, `c = (disc/w(s))^{1/12}`. -/
def FaltingsEllipticArchimedeanInput.ofNorm (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K)
    {s : K} (hs : s ≠ 0)
    (P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A)
    (dz : ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth) (isDz : U.IsDz dz)
    (hnorm : FaltingsT1NNormIdentity lam1 s P U dz) :
    FaltingsEllipticArchimedeanInput lam1 s w P U where
  dz := dz
  isDz := isDz
  frame := faltingsT1NCoeff s U • dz
  coeff := faltingsT1NCoeff s U
  frame_eq := rfl
  metric := by
    rw [faltingsEllipticL2Norm_smul]
    have hws : 0 < ‖w.embedding s‖ := norm_pos_iff.2 ((map_ne_zero _).2 hs)
    have hc : ‖faltingsT1NCoeff s U‖ ^ 12 = ‖faltingsT1NDisc U‖ / ‖w.embedding s‖ := by
      rw [← norm_pow, faltingsT1NCoeff_pow, norm_div]
    have hN := faltingsEllipticL2Norm_nonneg P dz
    have h12 : (‖faltingsT1NCoeff s U‖ * faltingsEllipticL2Norm P dz) ^ 12 =
        Real.exp (lam1.logMetric w) ^ 12 := by
      rw [mul_pow, hc]
      unfold FaltingsT1NNormIdentity at hnorm
      field_simp
      linarith
    rw [(pow_left_inj₀ (mul_nonneg (norm_nonneg _) hN) (Real.exp_pos _).le
      (by norm_num : (12 : ℕ) ≠ 0)).1 h12, Real.log_exp]
  section_eq := faltingsT1NCoeff_section hs U

/-- **Converse**: every archimedean input with `‖frame‖_{L²} > 0` satisfies the norm identity, so
`FaltingsT1NNormIdentity` is exactly the content of `metric` + `section_eq`. -/
theorem FaltingsEllipticArchimedeanInput.normIdentity
    {lam1 : ArithCoh.Parshin.MetrizedFractionalLine K} {s : K}
    {P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)}
    {U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A}
    (Ar : FaltingsEllipticArchimedeanInput lam1 s w P U)
    (hpos : 0 < faltingsEllipticL2Norm P Ar.frame) :
    FaltingsT1NNormIdentity lam1 s P U Ar.dz := by
  unfold FaltingsT1NNormIdentity
  have hm : Real.exp (lam1.logMetric w) = ‖Ar.coeff‖ * faltingsEllipticL2Norm P Ar.dz := by
    rw [Ar.metric, Real.exp_log hpos, Ar.frame_eq, faltingsEllipticL2Norm_smul]
  have hsec : ‖w.embedding s‖ * ‖Ar.coeff‖ ^ 12 = ‖faltingsT1NDisc U‖ := by
    rw [← norm_pow, ← norm_mul]
    exact congrArg norm Ar.section_eq
  rw [hm, mul_pow, ← mul_assoc, hsec]

end Generic

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]

local instance faltingsT1NTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding

/-- **Theorem 7(b) (p. 419), `λ₁ = λ(RΓ(ω̂))` built, `hlam1` discharged, `Ar.metric` discharged.**
The archimedean input is the single norm identity `hnorm w` (`FaltingsT1NNormIdentity`) for
`lam1 = λ(RΓ(ω̂))`, whose metric at `w` is `log ν_{ω̂,w}(vol)` (`rfl`), and `dz` the normalised form
of the genus-one uniformization. Remaining inputs: `M` (N02 at `g = 1`, N04) and `hnorm`. -/
theorem faltingsElliptic_theorem7b_lambda_norm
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
    (hnorm : ∀ w : InfinitePlace K, FaltingsT1NNormIdentity
      (actualRRGreenLambdaLine C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P
        (fun w => faltingsEllipticGenusOneDensity hGI w.embedding (hg w))
        (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
          hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat) M.s (P w)
      (faltingsEllipticGenusOneUniformization hGI w.embedding (hg w))
      (faltingsEllipticGenusOneDz hGI w.embedding (hg w))) :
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
  faltingsElliptic_theorem7b_lambda C hregular hdim hSmooth P ν0 hν0Hom hν0Pos hGI omegaHat hg M
    (fun w => FaltingsEllipticArchimedeanInput.ofNorm _ M.s_ne_zero (P w) _
      (faltingsEllipticGenusOneDz hGI w.embedding (hg w))
      (faltingsEllipticGenusOneUniformization_isDz hGI w.embedding (hg w)) (hnorm w))

end ArithCoh.Faltings.Elliptic

#print axioms ArithCoh.Faltings.Elliptic.FaltingsEllipticArchimedeanInput.ofNorm
#print axioms ArithCoh.Faltings.Elliptic.FaltingsEllipticArchimedeanInput.normIdentity
#print axioms ArithCoh.Faltings.Elliptic.faltingsElliptic_theorem7b_lambda_norm
