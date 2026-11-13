import FaltingsNoetherTheorem6Serre
import FaltingsSingularFibresFinite
import FaltingsIfaceModuliSummed

/-! # Theorem 6 audit (Rev 8.9): d8 `FaltingsModuliInput` is Theorem 6 itself

Faltings 1984, §6, Theorem 6 (p.412): `12 χ(ω̂) = (ω̂, ω̂) + Σ_v δ_v + Σ_w ε_w (δ(X_w) + c)`.
The "closed" rows `faltingsNoether_theorem6_lambda_closed{,_serre}` assume d8
(`FaltingsModuliInput g N`, rr/FaltingsIfaceModuli.lean) and a d4 input
(`FaltingsMumfordInput`, rr/FaltingsIfaceMumford.lean). This file proves what those citations
contain.

## d4 has no Mumford content when the lines are free
* `faltingsMumfordInput_fabricated`: for ANY relative curve with finitely many singular fibres
  and ANY two reals `d₁, d₂` there are metrized lines `λ₁, λ₂` of degrees `d₁, d₂` and a
  `FaltingsMumfordInput` for them (lattices `𝒪_K` and `∏ v^{#nodes_v}`, section `1`). So
  "a d4 input for lines of degrees `χ(ω̂)`, `χ(2ω̂)`" exists for every surface (finiteness of the
  singular fibres is proved: `faltingsNoetherNodeCount_support_finite`).

## d8 is equivalent to the summed Noether formula (circular)
* `FaltingsNoetherChiForm g N`: `∃ c, ∀ K X` of genus `g`,
  `13 χ(ω̂) − χ(ω̂ + ω̂) = Σᶠ_v δ_v + Σ_w ε_w (δ(X_w) + c)`. No line, no section, no Mumford datum.
* **`faltingsModuliInput_iff_chiForm`**: `FaltingsModuliInput g N ↔ 2 ≤ g ∧ FaltingsNoetherChiForm g N`,
  at EVERY normalization `N`. The universally quantified `λ₁, λ₂, μ, M` of d8 drop out
  (`FaltingsMumfordInput.infiniteDelta_sum_eq` one way, the fabricated input the other way).
* `FaltingsNoetherPrintedForm g N`: Theorem 6 as printed, `χ(ω̂) = (1/12)((ω̂,ω̂) + Σ δ_v + Σ ε_w(δ+c))`.
  `faltingsNoetherChiForm_iff_printedForm`: under Theorem 3's consequence
  `χ(2ω̂) = χ(ω̂) + (ω̂, ω̂)` for every genus-`g` surface, the two forms are equivalent, hence
  **`faltingsModuliInput_iff_printedForm`**: d8 ⟺ (`2 ≤ g` and) Theorem 6 as printed.
* `faltingsCanonicalSerre_chi_two_omega`: that consequence of Theorem 3 holds at the canonical
  (Serre) normalization for every surface of genus `g ≥ 1` with GAGA in degree one
  (`faltingsTheorem3_canonical_serre`).
* **`faltingsNoether_theorem6_serre_of_moduli`**: d8 at the canonical normalization ALONE gives
  Theorem 6 (+ the p.402 δ formula) for every surface of genus `g` with GAGA in degree one, with
  no Mumford input and no minimality: the d4 hypothesis of `…_lambda_closed_serre` is redundant.

## Restructured route (N12 instead of d8)
* **`faltingsNoether_theorem6_serre_of_boundaryCoefficientsOne`**: the same conclusion from the
  per-place row N12 `FaltingsModuliBoundaryCoefficientsOne` at the canonical normalization
  (a section `s` of `λ(ω̂)^{13} ⊗ λ(2ω̂)^{-1}`, both λ-lines the BUILT Theorem-1 determinant
  lines, with `ord_v s = #nodes_v` and `−log ‖s‖_w = δ(X_w) + c` at every infinite place),
  `2 ≤ g`, genus and GAGA. N12 mentions neither `χ` nor the Arakelov pairing; Noether's formula is
  then derived from it by the project's own results (deg λ(D) = χ(D) for the built λ-lines,
  Theorem 3 / Riemann–Roch at `μ_Ar` with M5ce closed, the product formula). It is NOT the
  "classical" input either: its archimedean clause is the analytic heart of Faltings' proof
  (pp. 413–416; Moret-Bailly 1989). See FRR_ROADMAP_NOETHER.md "Rev 8.9 Theorem 6 audit".
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Theta
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Faltings.Lambda ArithCoh.Faltings.Lambda.RGamma
open ArithCoh.SerreLambda ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Parshin
open scoped nonZeroDivisors

namespace ArithCoh.Faltings.Noether

local instance faltingsTheorem6AuditTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsTheorem6AuditCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsTheorem6AuditT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

/-! ### Fabricated d4 inputs -/

section Fabricated

variable {K : Type} [Field K] [NumberField K]

/-- A fixed infinite place (used only to place a metric). -/
def faltingsAuditPlace (K : Type) [Field K] [NumberField K] : InfinitePlace K :=
  Classical.arbitrary (InfinitePlace K)

open scoped Classical in
/-- A metrized line with lattice `J` and degree `d`: the metric sits at one place. -/
def faltingsAuditLine (J : FractionalIdeal (𝓞 K)⁰ K) (hJ : J ≠ 0) (d : ℝ) :
    MetrizedFractionalLine K where
  lattice := J
  lattice_ne_zero := hJ
  logMetric w := if w = faltingsAuditPlace K then
    (-Real.log (FractionalIdeal.absNorm J : ℝ) - d) / ((faltingsAuditPlace K).mult : ℝ) else 0

open scoped Classical in
theorem faltingsAuditLine_degree (J : FractionalIdeal (𝓞 K)⁰ K) (hJ : J ≠ 0) (d : ℝ) :
    (faltingsAuditLine J hJ d).degree = d := by
  have hm : ((faltingsAuditPlace K).mult : ℝ) ≠ 0 := by
    exact_mod_cast (InfinitePlace.mult_pos (w := faltingsAuditPlace K)).ne'
  unfold MetrizedFractionalLine.degree faltingsAuditLine
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp
  ring

theorem faltingsAudit_tensorPower_lattice (L : MetrizedFractionalLine K) (n : ℕ) :
    (L.tensorPower n).lattice = L.lattice ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    show (L.tensorPower n).lattice * L.lattice = _
    rw [ih, pow_succ]

/-- The node ideal `∏_v v^{#nodes_v}`. -/
def faltingsAuditNodeIdeal (C : ProjectiveFlatRelativeCurve K) : FractionalIdeal (𝓞 K)⁰ K :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (faltingsNoetherNodeCount C v : ℤ)

theorem faltingsAuditNodeIdeal_ne_zero (C : ProjectiveFlatRelativeCurve K) :
    faltingsAuditNodeIdeal C ≠ 0 := by
  unfold faltingsAuditNodeIdeal
  refine finprod_induction (fun I : FractionalIdeal (𝓞 K)⁰ K => I ≠ 0) one_ne_zero
    (fun _ _ hx hy => mul_ne_zero hx hy) (fun v => ?_)
  refine zpow_ne_zero _ ?_
  rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
  exact v.ne_bot

/-- **d4 is satisfiable with fabricated lines.** For any relative curve with finitely many
singular fibres and any reals `d₁, d₂`, there are metrized lines of degrees `d₁, d₂` carrying a
`FaltingsMumfordInput`. So, at free lines pinned only by their degrees, d4 says nothing beyond
finiteness of the singular fibres. -/
theorem faltingsAudit_one_ne_zero : (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
  (MetrizedFractionalLine.unit (K := K)).lattice_ne_zero

theorem faltingsMumfordInput_fabricated (C : ProjectiveFlatRelativeCurve K)
    (hfin : (Function.support fun v => faltingsNoetherNodeCount C v).Finite) (d₁ d₂ : ℝ) :
    ∃ (lam1 lam2 : MetrizedFractionalLine K) (μ : K),
      Nonempty (FaltingsMumfordInput C lam1 lam2 μ) ∧ lam1.degree = d₁ ∧ lam2.degree = d₂ := by
  refine ⟨faltingsAuditLine 1 faltingsAudit_one_ne_zero d₁,
    faltingsAuditLine (faltingsAuditNodeIdeal C) (faltingsAuditNodeIdeal_ne_zero C) d₂, 1,
    ⟨⟨1, (one_ne_zero : (1 : K) ≠ 0), Or.inl rfl, fun v => ?_⟩⟩,
    faltingsAuditLine_degree _ _ _, faltingsAuditLine_degree _ _ _⟩
  have hlat : (faltingsMumfordLine (faltingsAuditLine 1 faltingsAudit_one_ne_zero d₁)
      (faltingsAuditLine (faltingsAuditNodeIdeal C) (faltingsAuditNodeIdeal_ne_zero C) d₂)).lattice =
      1 * (faltingsAuditNodeIdeal C)⁻¹ := by
    show ((faltingsAuditLine 1 faltingsAudit_one_ne_zero d₁).tensorPower 13).lattice *
      (faltingsAuditNodeIdeal C)⁻¹ = _
    rw [faltingsAudit_tensorPower_lattice]
    show (1 : FractionalIdeal (𝓞 K)⁰ K) ^ 13 * _ = _
    rw [one_pow]
  unfold faltingsNoetherSectionOrd
  rw [hlat, FractionalIdeal.spanSingleton_one, one_mul, one_mul, inv_inv]
  unfold faltingsAuditNodeIdeal
  rw [FractionalIdeal.count_finprod K v (fun v => (faltingsNoetherNodeCount C v : ℤ))]
  rw [Filter.eventually_cofinite]
  refine hfin.subset fun w hw => ?_
  simp only [Set.mem_setOf_eq, Nat.cast_eq_zero] at hw
  exact hw

/-- A d4 input forces finitely many singular fibres (`ord_v` of a nonzero section). -/
theorem faltingsMumfordInput_nodeSupport_finite {C : ProjectiveFlatRelativeCurve K}
    {lam1 lam2 : MetrizedFractionalLine K} {μ : K} (M : FaltingsMumfordInput C lam1 lam2 μ) :
    (Function.support fun v => faltingsNoetherNodeCount C v).Finite := by
  have h := FractionalIdeal.finite_factors (K := K)
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ M.s * (faltingsMumfordLine lam1 lam2).lattice⁻¹)
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun v hv => ?_
  simp only [Set.mem_setOf_eq]
  have := M.ord v
  unfold faltingsNoetherSectionOrd at this
  rw [this]
  exact_mod_cast hv

end Fabricated

/-! ### d8 ⟺ summed Noether -/

section Equivalence

/-- **The summed Noether formula in χ-form** (no line, no section): one `c` with
`13 χ(ω̂) − χ(ω̂ + ω̂) = Σᶠ_v δ_v + Σ_w ε_w (δ(X_w) + c)` for every `X` of genus `g`. -/
def FaltingsNoetherChiForm (g : ℕ) (N : FaltingsModuliNormalization g) : Prop :=
  ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
    FaltingsModuliHasGenus N X g →
    13 * faltingsModuliChi N X (N.omegaHat K X) -
        faltingsModuliChi N X (N.omegaHat K X + N.omegaHat K X) =
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsModuliDelta N X w + c)

/-- **Theorem 6 as printed** (p.412) at the normalization `N`, for every `X` of genus `g`. -/
def FaltingsNoetherPrintedForm (g : ℕ) (N : FaltingsModuliNormalization g) : Prop :=
  ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
    FaltingsModuliHasGenus N X g →
    faltingsModuliChi N X (N.omegaHat K X) =
      (1 / 12 : ℝ) * ((faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) +
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsModuliDelta N X w + c)))

/-- **d8 is the summed Noether formula** (every normalization `N`): the lines, the scalar and
the Mumford input quantified in `FaltingsModuliInput` drop out. -/
theorem faltingsModuliInput_iff_chiForm {g : ℕ} (N : FaltingsModuliNormalization g) :
    FaltingsModuliInput g N ↔ 2 ≤ g ∧ FaltingsNoetherChiForm g N := by
  constructor
  · intro hmod
    obtain ⟨c, hc⟩ := hmod.arch_defect
    refine ⟨hmod.two_le, c, fun K _ _ X hgen => ?_⟩
    obtain ⟨lam1, lam2, μ, ⟨M⟩, h1, h2⟩ := faltingsMumfordInput_fabricated X.C₀
      (ArithCoh.Faltings.HodgeIndex.faltingsNoetherNodeCount_support_finite X)
      (faltingsModuliChi N X (N.omegaHat K X))
      (faltingsModuliChi N X (N.omegaHat K X + N.omegaHat K X))
    have hsum := hc K X hgen lam1 lam2 μ M h1 h2
    have hM := M.infiniteDelta_sum_eq
    have hdef : ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * mumfordNormDefect M w := rfl
    rw [hdef, hsum, h1, h2] at hM
    linarith
  · rintro ⟨hg, c, hc⟩
    refine ⟨hg, c, fun K _ _ X hgen lam1 lam2 μ M h1 h2 => ?_⟩
    have hM := M.infiniteDelta_sum_eq
    have hdef : ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * mumfordNormDefect M w := rfl
    rw [hdef, h1, h2] at hM
    have := hc K X hgen
    rw [hM]
    linarith

/-- Under Theorem 3's consequence `χ(2ω̂) = χ(ω̂) + (ω̂, ω̂)` (for every genus-`g` surface), the
χ-form and the printed form of Noether's formula are equivalent. -/
theorem faltingsNoetherChiForm_iff_printedForm {g : ℕ} (N : FaltingsModuliNormalization g)
    (hRR : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliHasGenus N X g →
      faltingsModuliChi N X (N.omegaHat K X + N.omegaHat K X) =
        faltingsModuliChi N X (N.omegaHat K X) +
          (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X)) :
    FaltingsNoetherChiForm g N ↔ FaltingsNoetherPrintedForm g N := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun K _ _ X hgen => ?_⟩
    have h1 := hc K X hgen
    have h2 := hRR K X hgen
    rw [h2] at h1
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨c, fun K _ _ X hgen => ?_⟩
    have h1 := hc K X hgen
    have h2 := hRR K X hgen
    rw [h2]
    linarith

/-- **d8 ⟺ Theorem 6 as printed** (given Theorem 3's consequence for every genus-`g` surface). -/
theorem faltingsModuliInput_iff_printedForm {g : ℕ} (N : FaltingsModuliNormalization g)
    (hRR : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliHasGenus N X g →
      faltingsModuliChi N X (N.omegaHat K X + N.omegaHat K X) =
        faltingsModuliChi N X (N.omegaHat K X) +
          (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X)) :
    FaltingsModuliInput g N ↔ 2 ≤ g ∧ FaltingsNoetherPrintedForm g N := by
  rw [faltingsModuliInput_iff_chiForm, faltingsNoetherChiForm_iff_printedForm N hRR]

/-- **Summed N12 = d8 + the ideal-class part of Mumford's isomorphism.** When the λ-fields of
`N` have the degrees `χ(ω̂)`, `χ(ω̂ + ω̂)`, the summed row `FaltingsModuliBoundaryCoefficientsOneSummed`
is equivalent to d8 together with: for every `X` of genus `g` the Mumford line of the λ-fields
has a rational section with divisor `Σ_v #nodes_v · v`. So its archimedean clause adds nothing
to d8 (it is the summed Noether formula again); only the per-place row N12 says more. -/
theorem faltingsModuliBoundaryCoefficientsOneSummed_iff {g : ℕ}
    (N : FaltingsModuliNormalization g) (hg : 2 ≤ g)
    (hdeg1 : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      (N.lambdaOmega K X).degree = faltingsModuliChi N X (N.omegaHat K X))
    (hdeg2 : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      (N.lambdaOmega2 K X).degree =
        faltingsModuliChi N X (N.omegaHat K X + N.omegaHat K X)) :
    FaltingsModuliBoundaryCoefficientsOneSummed g N ↔
      FaltingsModuliInput g N ∧
        ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
          FaltingsModuliHasGenus N X g →
          ∃ s : K, s ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 K),
            faltingsNoetherSectionOrd (faltingsMumfordLine (N.lambdaOmega K X)
              (N.lambdaOmega2 K X)) s v = (faltingsNoetherNodeCount X.C₀ v : ℤ) := by
  constructor
  · intro h
    refine ⟨faltingsModuliInput_of_boundaryCoefficientsOneSummed N hg h hdeg1 hdeg2, ?_⟩
    obtain ⟨c, hc⟩ := h
    intro K _ _ X hgen
    obtain ⟨s, hs, hord, -⟩ := hc K X hgen
    exact ⟨s, hs, hord⟩
  · rintro ⟨hmod, hsec⟩
    obtain ⟨c, hc⟩ := hmod.arch_defect
    refine ⟨c, fun K _ _ X hgen => ?_⟩
    obtain ⟨s, hs, hord⟩ := hsec K X hgen
    let M : FaltingsMumfordInput X.C₀ (N.lambdaOmega K X) (N.lambdaOmega2 K X) s :=
      ⟨s, hs, Or.inl rfl, hord⟩
    refine ⟨s, hs, hord, ?_⟩
    have := hc K X hgen _ _ s M (hdeg1 K X) (hdeg2 K X)
    exact this

end Equivalence

/-! ### The canonical (Serre) normalization -/

section Canonical

variable {g : ℕ}

local notation "NS" => faltingsCanonicalLambdaNormalizationSerre g
  (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)

set_option maxHeartbeats 1000000 in
/-- Theorem 3 at the canonical normalization gives `χ(2ω̂) = χ(ω̂) + (ω̂, ω̂)`. -/
theorem faltingsCanonicalSerre_chi_two_omega (hg1 : 1 ≤ g)
    {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) :
    faltingsModuliChi NS X (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X) =
      faltingsModuliChi NS X (faltingsCanonicalOmegaHat X) +
        (faltingsModuliPairing NS X).pair (faltingsCanonicalOmegaHat X)
          (faltingsCanonicalOmegaHat X) := by
  have h1 := faltingsTheorem3_canonical_serre hg1
    (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)
    (fun _ _ _ X => faltingsCanonicalLambdaOmegaSerre X)
    (fun _ _ _ X => faltingsCanonicalLambdaOmega2Serre X) X hgen hGaga
    (faltingsCanonicalOmegaHat X)
  have h2 := faltingsTheorem3_canonical_serre hg1
    (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)
    (fun _ _ _ X => faltingsCanonicalLambdaOmegaSerre X)
    (fun _ _ _ X => faltingsCanonicalLambdaOmega2Serre X) X hgen hGaga
    (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X)
  set I := faltingsModuliPairing NS X with hI
  have e1 : I = faltingsModuliPairing (faltingsCanonicalNormalizationSerre g
      (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)
      (fun _ _ _ X => faltingsCanonicalLambdaOmegaSerre X)
      (fun _ _ _ X => faltingsCanonicalLambdaOmega2Serre X)) X := rfl
  rw [← e1] at h1 h2
  have hadd : I.pair (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X)
      (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X) =
      4 * I.pair (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) := by
    rw [I.add_right, I.add_left]
    ring
  have hadd' : I.pair (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X)
      (faltingsCanonicalOmegaHat X) =
      2 * I.pair (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) := by
    rw [I.add_left]
    ring
  rw [hadd, hadd'] at h2
  show faltingsModuliChi (faltingsCanonicalNormalizationSerre g
      (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)
      (fun _ _ _ X => faltingsCanonicalLambdaOmegaSerre X)
      (fun _ _ _ X => faltingsCanonicalLambdaOmega2Serre X)) X _ =
    faltingsModuliChi (faltingsCanonicalNormalizationSerre g
      (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)
      (fun _ _ _ X => faltingsCanonicalLambdaOmegaSerre X)
      (fun _ _ _ X => faltingsCanonicalLambdaOmega2Serre X)) X _ + _
  linarith

set_option maxHeartbeats 1000000 in
/-- **d8 alone gives Theorem 6 at the canonical normalization**: no Mumford input, no
minimality. For every `X` of genus `g` with GAGA in degree one: Noether's formula as printed,
and `δ(X_w)` satisfies the p.402 formula at every general configuration. -/
theorem faltingsNoether_theorem6_serre_of_moduli (hmod : FaltingsModuliInput g NS) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      ArakelovOmegaMetric.genus X.C = g →
      (∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) →
        (faltingsModuliChi NS X (faltingsCanonicalOmegaHat X) =
          (1 / 12 : ℝ) *
            ((faltingsModuliPairing NS X).pair
                (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
              ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
                ∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsModuliDelta NS X w + c)))) ∧
        ∀ (w : InfinitePlace K) (Pt : Fin g → ComplexRationalPoint X.C₀ w.embedding)
          (Q : ComplexRationalPoint X.C₀ w.embedding),
          FaltingsDeltaGeneral X.C₀ w.embedding g (faltingsCanonicalThetaNorm X g w)
            (faltingsCanonicalDetNorm X g w) Pt Q →
          faltingsCanonicalThetaNorm X g w Pt Q =
            Real.exp (-faltingsModuliDelta NS X w / 8) *
              faltingsDeltaRatio X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
                (faltingsCanonicalA X w) (X.connected w) g (faltingsCanonicalDetNorm X g w)
                Pt Q := by
  have hg2 := hmod.two_le
  obtain ⟨-, c, hc⟩ := (faltingsModuliInput_iff_chiForm NS).mp hmod
  refine ⟨c, fun K _ _ X hgen hGaga => ⟨?_, fun w Pt Q hgenl => ?_⟩⟩
  · have h1 := hc K X (faltingsModuliHasGenus_of_genus X NS hgen)
    have h2 := faltingsCanonicalSerre_chi_two_omega (le_trans (by norm_num) hg2) X hgen hGaga
    have e2 : faltingsModuliChi NS X (FaltingsModuliNormalization.omegaHat (NS) K X + FaltingsModuliNormalization.omegaHat (NS) K X) =
        faltingsModuliChi NS X (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X) := rfl
    have e1 : faltingsModuliChi NS X (FaltingsModuliNormalization.omegaHat (NS) K X) =
        faltingsModuliChi NS X (faltingsCanonicalOmegaHat X) := rfl
    rw [e1, e2, h2] at h1
    linarith
  · have hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth :=
      faltingsCanonical_analyticGenus_pos X (le_trans (by norm_num) hg2) hgen hGaga
    have hRC := faltingsCanonicalThetaClassical_holds X (le_trans (by norm_num) hg2) hgen hGaga
    exact faltingsDelta_formula (faltingsCanonicalDeltaSpec X g w (hg w) (hRC w)
      (faltingsCanonicalThetaVanishing_holds X w (hRC w))) Pt Q hgenl

set_option maxHeartbeats 1000000 in
/-- **Restructured Theorem 6: from N12 instead of d8.** The per-place row
`FaltingsModuliBoundaryCoefficientsOne` at the canonical normalization (a section of the Mumford
line of the BUILT λ-lines with divisor `Σ_v #nodes_v · v` and `−log ‖s‖_w = δ(X_w) + c`), with
`2 ≤ g`, gives Theorem 6 as printed (+ p.402) for every `X` of genus `g` with GAGA in degree one.
The step from N12 to Noether uses only the project's results: `deg λ(D) = χ(D)` for the built
λ-lines, Theorem 3 at `μ_Ar`, and the product formula. -/
theorem faltingsNoether_theorem6_serre_of_boundaryCoefficientsOne (hg2 : 2 ≤ g)
    (hN12 : FaltingsModuliBoundaryCoefficientsOne g NS) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      ArakelovOmegaMetric.genus X.C = g →
      (∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) →
        (faltingsModuliChi NS X (faltingsCanonicalOmegaHat X) =
          (1 / 12 : ℝ) *
            ((faltingsModuliPairing NS X).pair
                (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
              ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
                ∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsModuliDelta NS X w + c)))) ∧
        ∀ (w : InfinitePlace K) (Pt : Fin g → ComplexRationalPoint X.C₀ w.embedding)
          (Q : ComplexRationalPoint X.C₀ w.embedding),
          FaltingsDeltaGeneral X.C₀ w.embedding g (faltingsCanonicalThetaNorm X g w)
            (faltingsCanonicalDetNorm X g w) Pt Q →
          faltingsCanonicalThetaNorm X g w Pt Q =
            Real.exp (-faltingsModuliDelta NS X w / 8) *
              faltingsDeltaRatio X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
                (faltingsCanonicalA X w) (X.connected w) g (faltingsCanonicalDetNorm X g w)
                Pt Q :=
  faltingsNoether_theorem6_serre_of_moduli
    (faltingsModuliInput_of_boundaryCoefficientsOne NS hg2 hN12
      (fun _ _ _ X => faltingsCanonicalLambdaLineSerre_degree X _ _ _ _)
      (fun _ _ _ X => faltingsCanonicalLambdaLineSerre_degree X _ _ _ _))

end Canonical

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Noether.faltingsAuditLine_degree
#print axioms ArithCoh.Faltings.Noether.faltingsMumfordInput_fabricated
#print axioms ArithCoh.Faltings.Noether.faltingsMumfordInput_nodeSupport_finite
#print axioms ArithCoh.Faltings.Noether.faltingsModuliInput_iff_chiForm
#print axioms ArithCoh.Faltings.Noether.faltingsNoetherChiForm_iff_printedForm
#print axioms ArithCoh.Faltings.Noether.faltingsModuliInput_iff_printedForm
#print axioms ArithCoh.Faltings.Noether.faltingsModuliBoundaryCoefficientsOneSummed_iff
#print axioms ArithCoh.Faltings.Noether.faltingsCanonicalSerre_chi_two_omega
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_theorem6_serre_of_moduli
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_theorem6_serre_of_boundaryCoefficientsOne
