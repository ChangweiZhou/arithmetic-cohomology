import FaltingsLambdaNormalization
import FaltingsIfaceModuli
import FaltingsModuliMinimal
import FaltingsRRM5ceClose
import FaltingsThetaPicDelta
import FaltingsArakelovAdmissibleOmegaFinal2
import FaltingsArakelovAdmissibleOmegaGenus
import FaltingsRRActualCanonicalDegree

/-! # M7: Faltings' Theorem 6 (Noether's formula, p.412) at the canonical choices

Faltings 1984, p.412 [p✓]: *for a semi-stable (minimal, regular) arithmetic surface `X/O_K`
of genus `g ≥ 2`, `χ(ω_X) = (1/12)(⟨ω_X, ω_X⟩ + δ)`, `δ = Σ_v δ_v`, with
`δ_v = log q_v · #(singular points of F_v)` for finite `v` and `δ_v = ε_v · (an invariant of the
Riemann surface X_v)` for infinite `v`.* The invariant is `δ(X_v) + c` for one universal `c`
(p.416, N14), with `δ(X_v)` the §3 invariant of p.402 (d5).

## The canonical choices (no free field; module `canonical`)

For `X : FaltingsModuliSurface K` and an infinite place `w`:
* `faltingsCanonicalP X w` — the canonical finite frame partition of `X_w` (pairing and χ are
  independent of it, M5g);
* `faltingsCanonicalA X w` — `μ_Ar = arakelovMuAr` (when `g(X_w) > 0`, which holds here);
* `faltingsCanonicalH X w` — the canonical metric on `O`;
* `faltingsCanonicalNu0 X w` — M5d's `faltingsLambdaNu0` (Hodge metric on λ(O), T1-N);
* `faltingsCanonicalOmegaHat X` — `K̂ = arakelovCanonicalDivisor ω_rel c_w` with
  `ω_rel = frrCanonicalOmegaRel` and the M5ce constant `c_w = m5ceLogRatioMean w`;
  `faltingsCanonicalEOmegaHat X : O(K̂) ≅ ω` (the finite part of `K̂` is `ω_rel`);
* `faltingsCanonicalThetaNorm X g w` — `‖θ‖(P₁+…+P_g−Q)` of rr/FaltingsThetaPicDelta.lean when
  `g = genus(X_w)` and the classical Riemann interface holds at some base point (Θ lane);
* `faltingsCanonicalNormalization g detNorm lamΩ lamΩ2 : FaltingsModuliNormalization g` — all
  of the above; `detNorm` (‖det ω_j(P_k)‖, D04) and the λ-lines `lamΩ, lamΩ2` (only read by the
  N12 shape, not by d8 or this file) are its remaining parameters.

## The theorem

`faltingsNoether_theorem6_printed`: from d8 at the canonical normalization, there is ONE
constant `c` such that for every semi-stable minimal `X` of genus `g` with
* GAGA in degree one at every place (`ArakelovGagaH1Unit`),
* the two M5ce-close Props `ArakelovOmegaRelGreenAdmissible`, `ArakelovOmegaRelGreenContinuous`,
* a Mumford input `M` (d4) whose λ-lines have the degrees `χ(ω̂)`, `χ(ω̂ + ω̂)` (N11),
`χ(ω̂) = (1/12)((ω̂, ω̂) + Σᶠ_v log q_v·#Sing(F_v) + Σ_w ε_w (δ(X_w) + c))`.
`faltingsNoether_theorem6_printed_spec` is the same with `δ(X_w)` replaced by the `delta`
field of a p.402 spec (D04, `FaltingsDeltaSpec`).
-/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module IsDedekindDomain
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Faltings.Lambda ArithCoh.Theta
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.Noether

local instance faltingsTheorem6PrintedTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsTheorem6PrintedCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsTheorem6PrintedT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

/-! ### The core: Theorem 6 from RR, M5ce and d4 (any `P`, `A`, `ν0`) -/

section Core

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]

local notation "C₀" => C.toProjectiveFlatRelativeCurve

/-- **Theorem 6, core form.** RR (`RR.riemannRoch` with the auxiliary `ω_rel`), M5ce's
`κ_ω = (·, K̂)` and the degree formula of the Mumford input give
`χ(K̂) = (1/12)((K̂, K̂) + Σᶠ_v δ_v + Σ_w ε_w δ_w)`. -/
theorem faltingsNoether_theorem6_core
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C₀ w.embedding (complexLine C₀ w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (omega_rel : RR.Divisor C₀)
    (eOmega : RR.divisorSheaf C₀ hregular hdim omega_rel ≅ omegaAdj C)
    (Khat : RR.Divisor C₀)
    (hκ : ∀ D : RR.Divisor C₀,
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
          omega_rel eOmega D =
        (actualRRIntersection C₀ hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)).pair D Khat)
    (lam1 lam2 : ArithCoh.Parshin.MetrizedFractionalLine K) (mumfordScalar : K)
    (M : FaltingsMumfordInput C₀ lam1 lam2 mumfordScalar)
    (hlam1 : lam1.degree =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos Khat)
    (hlam2 : lam2.degree =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos (Khat + Khat)) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos Khat =
      (1 / 12 : ℝ) *
        ((actualRRIntersection C₀ hregular hdim hSmooth P A
            (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)).pair
            Khat Khat +
          ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
            ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w)) := by
  set I := actualRRIntersection C₀ hregular hdim hSmooth P A
    (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) with hI
  have rr := RR.riemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel eOmega hGI
  have h1 := rr Khat
  have h2 := rr (Khat + Khat)
  rw [hκ] at h1 h2
  rw [← hI] at h1 h2
  have hadd : I.pair (Khat + Khat) (Khat + Khat) = 4 * I.pair Khat Khat := by
    rw [I.add_right, I.add_left]
    ring
  have hadd' : I.pair (Khat + Khat) Khat = 2 * I.pair Khat Khat := by
    rw [I.add_left]
    ring
  rw [hadd, hadd'] at h2
  have hM := M.degree_eq_delta
  rw [hlam1, hlam2] at hM
  linarith

end Core

/-! ### The canonical choices -/

section Canonical

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- The canonical frame partition of `X_w`. -/
def faltingsCanonicalP (w : InfinitePlace K) :
    ComplexFibreFiniteFramePartition X.C₀ w.embedding X.smooth
      (SheafOfModules.unit X.C.X.ringCatSheaf) :=
  complexFibreCanonicalUnitPartition X.C₀ w.embedding X.smooth

/-- **`A = μ_Ar`** (Arakelov's volume form; the partition density off `g(X_w) > 0`). -/
def faltingsCanonicalA (w : InfinitePlace K) :
    ComplexFibreSmoothAreaDensity X.C₀ w.embedding X.smooth
      (SheafOfModules.unit X.C.X.ringCatSheaf) :=
  if hg : 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth then
    arakelovMuAr X.C w.embedding X.smooth X.geomIrred hg
  else complexFibreSmoothAreaDensityOfPartition X.C₀ w.embedding X.smooth _
    (faltingsCanonicalP X w)

theorem faltingsCanonicalA_eq
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth) :
    faltingsCanonicalA X = m5ceMuAr X.C X.smooth X.geomIrred hg := by
  funext w
  exact dif_pos (hg w)

/-- The canonical metric on `O` over `X_w`. -/
def faltingsCanonicalH (w : InfinitePlace K) :
    ComplexFibreSmoothLineCoefficientMetric X.C₀ w.embedding X.smooth
      (SheafOfModules.unit X.C.X.ringCatSheaf) :=
  complexFibreCanonicalUnitMetric X.C₀ w.embedding X.smooth

/-- **`ν0` (M5d, T1-N)**: the Hodge metric on λ(O) of `X_w`. -/
def faltingsCanonicalNu0 (w : InfinitePlace K) :
    pointLambda X.C₀ w.embedding (complexLine X.C₀ w.embedding
      (SheafOfModules.unit X.C.X.ringCatSheaf)) → ℝ :=
  faltingsLambdaNu0 X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w)
    (faltingsCanonicalH X w) X.geomIrred

/-- The canonical `ω_rel` (finite Cartier divisor of `ω`). -/
abbrev faltingsCanonicalOmegaRel : RR.Divisor X.C₀ :=
  frrCanonicalOmegaRel X.C X.regular X.dim

/-- The M5ce constants `c_w` (mean log ratio of the Green and residue metrics) at `μ_Ar`. -/
def faltingsCanonicalOmegaConst : InfinitePlace K → ℝ :=
  m5ceLogRatioMean X.C X.regular X.dim X.smooth (faltingsCanonicalP X) (faltingsCanonicalA X)
    X.connected (faltingsCanonicalOmegaRel X) (frrCanonicalEOmega X.C X.regular X.dim)

/-- **`ω̂ = K̂ = ω_rel + Σ_w c_w F_w`** (M5ce). -/
def faltingsCanonicalOmegaHat : RR.Divisor X.C₀ :=
  arakelovCanonicalDivisor X.C (faltingsCanonicalOmegaRel X) (faltingsCanonicalOmegaConst X)

theorem faltingsCanonicalOmegaHat_fst :
    (faltingsCanonicalOmegaHat X).1 = (faltingsCanonicalOmegaRel X).1 := by
  unfold faltingsCanonicalOmegaHat arakelovCanonicalDivisor
  rw [Prod.fst_add, Prod.fst_sum]
  simp [infiniteFibre, includeInfinite]

theorem faltingsCanonicalOmegaHat_sheaf :
    RR.divisorSheaf X.C₀ X.regular X.dim (faltingsCanonicalOmegaHat X) =
      RR.divisorSheaf X.C₀ X.regular X.dim (faltingsCanonicalOmegaRel X) := by
  have key : ∀ D D' : RR.Divisor X.C₀, D.1 = D'.1 →
      RR.divisorSheaf X.C₀ X.regular X.dim D = RR.divisorSheaf X.C₀ X.regular X.dim D' := by
    rintro ⟨d, r⟩ ⟨d', r'⟩ h
    simp only at h
    subst h
    rfl
  exact key _ _ (faltingsCanonicalOmegaHat_fst X)

/-- `O(K̂) ≅ ω` (the finite part of `K̂` is `ω_rel`). -/
def faltingsCanonicalEOmegaHat :
    RR.divisorSheaf X.C₀ X.regular X.dim (faltingsCanonicalOmegaHat X) ≅ omegaAdj X.C :=
  eqToIso (faltingsCanonicalOmegaHat_sheaf X) ≪≫ frrCanonicalEOmega X.C X.regular X.dim

/-- The classical Riemann interface (Θ lane) at genus `g` on `X_w`, at some base point. -/
def FaltingsCanonicalThetaClassical (g : ℕ) (w : InfinitePlace K) : Prop :=
  g = genus (complexFibrePartitionHolAtlas X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)) ∧
    ∃ p₀ : ComplexRationalPoint X.C₀ w.embedding,
      haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨p₀⟩
      haveI := X.connected w
      (xSigmaMarkingD X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
        (X.connected w)).RiemannClassical p₀

/-- **`‖θ‖(P₁ + … + P_g − Q)`** (D02, rr/FaltingsThetaPicDelta.lean) on `X_w`, when the classical
Riemann interface holds at genus `g` (otherwise `0`). -/
def faltingsCanonicalThetaNorm (g : ℕ) (w : InfinitePlace K) :
    (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ComplexRationalPoint X.C₀ w.embedding → ℝ :=
  if h : FaltingsCanonicalThetaClassical X g w then
    haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨h.2.choose⟩
    fun Pt Q => xSigmaThetaNormPic X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
      (X.connected w) h.2.choose_spec (Pt ∘ Fin.cast h.1.symm) Q
  else fun _ _ => 0

end Canonical

/-- **The canonical normalization** (module doc). Remaining parameters: `detNorm`
(‖det ω_j(P_k)‖, D04/G05 worker) and the λ-lines read only by the N12 shape. -/
def faltingsCanonicalNormalization (g : ℕ)
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K) :
    FaltingsModuliNormalization g where
  P _ _ _ X := faltingsCanonicalP X
  A _ _ _ X := faltingsCanonicalA X
  ν0 _ _ _ X := faltingsCanonicalNu0 X
  ν0_hom _ _ _ _ _ c x := faltingsLambdaNu0_smul _ _ _ _ _ _ _ c x
  ν0_pos _ _ _ _ _ x hx := faltingsLambdaNu0_pos _ _ _ _ _ _ _ x hx
  omegaHat _ _ _ X := faltingsCanonicalOmegaHat X
  eOmegaHat _ _ _ X := faltingsCanonicalEOmegaHat X
  thetaNorm _ _ _ X w := faltingsCanonicalThetaNorm X g w
  detNorm := detNorm
  lambdaOmega := lamΩ
  lambdaOmega2 := lamΩ2

/-! ### Genus -/

section Genus

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- `genus(X_K) = g` gives `FaltingsModuliHasGenus` at any normalization:
`(K_X, F_w) = ε_w · deg(ω_rel,K) = ε_w (2g − 2)`. -/
theorem faltingsModuliHasGenus_of_genus {g : ℕ} (N : FaltingsModuliNormalization g)
    (hgen : ArakelovOmegaMetric.genus X.C = g) : FaltingsModuliHasGenus N X g := by
  intro w
  unfold faltingsModuliPairing
  rw [ArakelovPairingSpec.actual_fibre_right]
  have hdeg := actualRRCanonicalDegree_from_existingS3B X.C X.regular X.dim w.embedding X.smooth
    X.geomIrred (frrCanonicalOmegaRel X.C X.regular X.dim) (frrCanonicalEOmega X.C X.regular X.dim)
  unfold ArakelovOmegaMetric.genus at hgen
  rw [hgen] at hdeg
  rw [one_mul]
  congr 1

/-- GAGA in degree one at one place and `g ≥ 1` give `g(X_w) > 0`. -/
theorem faltingsCanonical_analyticGenus_pos {g : ℕ} (hg : 1 ≤ g)
    (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth)
    (w : InfinitePlace K) : 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth := by
  have h := arakelovOmegaGenusComparison_of_gagaH1 X.C w.embedding X.smooth
    (arakelovGagaH1UnitFinrank_of_bijective X.C w.embedding X.smooth (hGaga w))
  unfold ArakelovOmegaGenusComparison at h
  rw [← h, hgen]
  omega

end Genus

/-! ### Theorem 6 as printed -/

set_option maxHeartbeats 1000000 in
/-- **Faltings, Theorem 6 (p.412), as printed, at the canonical choices.**

There is one constant `c` (p.416) such that for every number field `K` and every semi-stable
(bundled in `X`) minimal regular `X/O_K` of genus `g`:
`χ(ω̂) = (1/12)((ω̂, ω̂) + Σᶠ_v log q_v · #Sing(F_v) + Σ_w ε_w · (δ(X_w) + c))`,
with `χ` at `A = μ_Ar` and the M5d normalization `ν0`, `ω̂ = K̂` (M5ce), `δ(X_w)` the §3
invariant (d5) with the canonical `‖θ‖`.

Remaining named inputs (owners):
* `hmod : FaltingsModuliInput g N` — d8, the moduli uniformity (N05–N07, N12, S9); a
  permanent classical-moduli hypothesis (decision in force; Deligne session / N lane);
* `detNorm` — ‖det ω_j(P_k)‖ (D04, the δ-instance worker); it enters only through `δ(X_w)`;
* `hGaga` — `ArakelovGagaH1Unit` at every place (GAGA in degree one, G05 / GAGA worker);
* `hG`, `hGc` — `ArakelovOmegaRelGreenAdmissible`, `ArakelovOmegaRelGreenContinuous`
  (M5ce-close, Λ lane), at the canonical choices;
* `M` — d4 `FaltingsMumfordInput` (Mumford's isomorphism, permanent hypothesis, Deligne
  session), together with `hlam1`, `hlam2`: its λ-lines are λ(p_*ω), λ(p_*ω²) with the
  Theorem-1 metrics (N11/X02, N lane; d8 is quantified over exactly these inputs);
* `hmin` — minimality, a printed hypothesis (consumed by the producers of `M` and d8; not used
  in this proof). -/
theorem faltingsNoether_theorem6_printed {g : ℕ}
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K)
    (hmod : FaltingsModuliInput g (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2)) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliMinimal (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X →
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
        lam1.degree = faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X
          (faltingsCanonicalOmegaHat X) →
        lam2.degree = faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X
          (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X) →
        faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X
            (faltingsCanonicalOmegaHat X) =
          (1 / 12 : ℝ) *
            ((faltingsModuliPairing (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X).pair
                (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
              ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (faltingsModuliDelta (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X w +
                    c))) := by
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
    (faltingsCanonicalA X) (faltingsCanonicalNu0 X)
    (fun w c x => faltingsLambdaNu0_smul _ _ _ _ _ _ _ c x)
    (fun w x hx => faltingsLambdaNu0_pos _ _ _ _ _ _ _ x hx) X.geomIrred
    (faltingsCanonicalOmegaRel X) (frrCanonicalEOmega X.C X.regular X.dim)
    (faltingsCanonicalOmegaHat X) hκ lam1 lam2 mumfordScalar M hlam1 hlam2
  have hsum := hc K X (faltingsModuliHasGenus_of_genus X _ hgen) lam1 lam2 mumfordScalar M
    hlam1 hlam2
  have hdef : ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * mumfordNormDefect M w := rfl
  rw [hdef, hsum] at h6
  exact h6

set_option maxHeartbeats 1000000 in
/-- **Theorem 6 as printed, with the D04 spec.** The same as `faltingsNoether_theorem6_printed`,
with `δ(X_w)` read as the `delta` of any p.402 spec `S w` (D04, `FaltingsDeltaSpec`, owned by the
δ-instance worker): `‖θ‖(P₁+…+P_g−Q) = exp(−δ/8)·‖det ω_j(P_k)‖·Π_j G(P_j,Q)/Π_{j<k} G(P_j,P_k)`
at every general configuration. -/
theorem faltingsNoether_theorem6_printed_spec {g : ℕ}
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K)
    (hmod : FaltingsModuliInput g (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2)) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (S : ∀ w : InfinitePlace K, FaltingsDeltaSpec X.C₀ w.embedding X.smooth
        (faltingsCanonicalP X w) (faltingsCanonicalA X w) (X.connected w) g
        (faltingsCanonicalThetaNorm X g w) (detNorm K X w)),
      FaltingsModuliMinimal (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X →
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
        lam1.degree = faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X
          (faltingsCanonicalOmegaHat X) →
        lam2.degree = faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X
          (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X) →
        faltingsModuliChi (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X
            (faltingsCanonicalOmegaHat X) =
          (1 / 12 : ℝ) *
            ((faltingsModuliPairing (faltingsCanonicalNormalization g detNorm lamΩ lamΩ2) X).pair
                (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
              ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
                ∑ w : InfinitePlace K, (w.mult : ℝ) * ((S w).delta + c))) := by
  obtain ⟨c, hc⟩ := faltingsNoether_theorem6_printed detNorm lamΩ lamΩ2 hmod
  refine ⟨c, ?_⟩
  intro K _ _ X S hmin hgen hGaga hG hGc lam1 lam2 mumfordScalar M hlam1 hlam2
  rw [hc K X hmin hgen hGaga hG hGc lam1 lam2 mumfordScalar M hlam1 hlam2]
  congr 3
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [(S w).unique]
  rfl

end ArithCoh.Faltings.Noether
