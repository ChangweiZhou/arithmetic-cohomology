import FaltingsTheorem4Index

/-! # Faltings 1984, Theorem 5(a), (b) (p. 410), repaired (Roadmap Rev 8.8)

## The defect
`faltingsTheorem5a_final` / `faltingsTheorem5b_final` (rr/FaltingsTheorem5Closed.lean) assume the
citation `FaltingsTheorem5ThetaInputsAll g N`, which is FALSE as stated: it asserts H05 on every
minimal surface of genus `g`, hence a `K`-rational divisor of degree `g − 1` on each
(`Theta4Index.faltingsTheorem5ThetaInputsAll_forces_index`), which fails for curves whose index does
not divide `g − 1` (e.g. genus-2 curves of index 2). Those finals are therefore vacuous.

## Where Theorem 5 uses Theorem 4
Only in `FaltingsTheorem5SectionInputs g N` (rr/FaltingsTheorem5.lean), the input on the
base-changed surfaces `X'` of p. 410: its first component is the LAST ASSERTION of Theorem 4 on `X'`
(`FaltingsHodgeIndexNonpos N X'`, consumed by C03 via `canonical_section_bound_of_hodge`); the old
proof `faltingsTheorem5SectionInputs_serre` produced it with `faltingsHodge_index_nonpos_families`
from `FaltingsTheorem5ThetaInputsAll`. Nothing else in the 5(a)/5(b) chain uses a theta datum.

## The repair
`faltingsTheorem5SectionInputs_repaired` produces the last assertion on every `X'` of genus `g` with
`Theta4Index.faltingsHodge_index_nonpos_index` (Rev 8.7, no index / off-`Θ` restriction), whose
citations are `FaltingsResolvedBaseChangeOffTheta`, `FaltingsTheorem4OnThetaInputsAll`,
`FaltingsThetaOffThetaShiftsAll` and `FaltingsNormalizationMuArAll`. The last one is PROVED here at
the canonical normalization (`faltingsNormalizationMuArAll_serre`: `faltingsCanonicalA = μ_Ar` at
positive genus), so it is no longer a hypothesis. The two extra standing inputs of `…_index` on `X'`
are DERIVED: `g(X'_w) > 0` from GAGA (`faltingsTheorem5_analyticGenus_pos`) and `ConnectedSpace X'_w(ℂ)`
from `hGI` + nonemptiness at positive genus (`complexRationalPoint_nonempty_of_genus_pos`).

The base-change citation is also narrowed: instead of the whole `FaltingsArithmeticBaseChange g N`
(whose fields `intersection`/`haarChi` (A05, X03 on plain fibre products) are NOT used by Theorem 5,
and whose `intersection` field carries the unverified caveat that `actualRRIntersection` reads
`P, A` only through area measure and Green potential), the repaired theorems take only its field
`FaltingsSemistableBaseChangeSections g N` (p. 410 reduction to sections). `FaltingsArithmeticBaseChange`
and `FaltingsArithmeticBaseChangeResolved` imply the two base-change inputs used
(`.semistableSections`, `.resolvedOffTheta`).

## Final theorems (canonical normalization `faltingsCanonicalNormalizationSerre`, Rev 8.0)
* **`faltingsTheorem5b_repaired`**: `(ω̂, D) ≥ (ω̂, ω̂)/(4g(g−1)) · deg D` for positive `D`.
* **`faltingsTheorem5a_repaired`**: `(ω̂, ω̂) ≥ 0`.
Same conclusions as the `_final` versions (canonical `P`, `A = μ_Ar`, `ω̂ = K̂`; no free variable).
Citations: `FaltingsGagaH1UnitAll`, `FaltingsSemistableBaseChangeSections`,
`FaltingsResolvedBaseChangeOffTheta`, `FaltingsTheorem4OnThetaInputsAll`,
`FaltingsThetaOffThetaShiftsAll`; for 5(a) at `X` also Γb, `FaltingsGagaSectionDictionary`,
`FaltingsGagaRealGram`, Jacobi/Abel/pair generation at base points `p₀`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge ArithCoh.Faltings.RRCorollary
open ArithCoh.Faltings.R08 ArithCoh.Faltings.Theta4Index
open scoped Classical BigOperators

namespace ArithCoh.Faltings.HodgeIndex

local instance faltingsT5RepPointTopology {L : Type} [Field L] [NumberField L]
    (C : ProjectiveFlatRelativeCurve L) (σ : L →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance faltingsT5RepPointMeasurable {L : Type} [Field L] [NumberField L]
    (C : ProjectiveFlatRelativeCurve L) (σ : L →+* ℂ) :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)

variable {g : ℕ}
  (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
  (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
    ArithCoh.Parshin.MetrizedFractionalLine K)

/-- **`FaltingsNormalizationMuArAll` holds at the canonical normalization** (so it is not a
citation there): `faltingsCanonicalA X = μ_Ar` at every place of positive genus. -/
theorem faltingsNormalizationMuArAll_serre :
    FaltingsNormalizationMuArAll (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) := by
  intro K _ _ X hgX
  funext w
  exact dif_pos (hgX w)

/-- `X_w(ℂ)` is connected at a place of positive genus (preconnected by `hGI`, nonempty since a
nonzero holomorphic form has a chart). -/
theorem faltingsTheorem5_connectedSpace_of_genus {K : Type} [Field K] [NumberField K]
    (X : FaltingsModuliSurface K) (w : InfinitePlace K)
    (hgX : 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth) :
    ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  { toPreconnectedSpace := X.connected w,
    toNonempty := complexRationalPoint_nonempty_of_genus_pos X.C₀ w.embedding X.smooth hgX }

/-- The p. 410 reduction to sections (the field `semistableSections` of
`FaltingsArithmeticBaseChange`) alone gives `FaltingsTheorem5BaseChange` (with `e = [K' : K]`). -/
theorem faltingsTheorem5BaseChange_of_semistableSections {N : FaltingsModuliNormalization g}
    (hSec : FaltingsSemistableBaseChangeSections g N) : FaltingsTheorem5BaseChange g N := by
  intro K _ _ X hgen hmin p hp
  obtain ⟨K', _, _, _, X', π, S, -, hgen', hmin', hsec, hcard, hsum, hsq⟩ :=
    hSec K X hgen hmin p hp
  exact ⟨K', inferInstance, inferInstance, X', (Module.finrank K K' : ℝ), S,
    faltingsArithBC_finrank_pos K K', hgen', hmin', fun s hs => (hsec s hs).1, hcard, hsum, hsq⟩

/-- **`FaltingsTheorem5SectionInputs` at the canonical normalization, repaired**: the last assertion
of Theorem 4 on every `X'` of genus `g` by `faltingsHodge_index_nonpos_index` (Rev 8.7, satisfiable
citations; `FaltingsNormalizationMuArAll` proved; `g(X'_w) > 0` and connectedness derived), the
slot by `faltingsTheorem5CanonicalSlot_serre`. No `FaltingsTheorem5ThetaInputsAll`. -/
theorem faltingsTheorem5SectionInputs_repaired (hg : 2 ≤ g) (hGaga : FaltingsGagaH1UnitAll)
    (hRes : FaltingsResolvedBaseChangeOffTheta g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hT4 : FaltingsTheorem4OnThetaInputsAll g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hShift : FaltingsThetaOffThetaShiftsAll) :
    FaltingsTheorem5SectionInputs g (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) := by
  intro K' _ _ X' hgen' _
  have hgX' := faltingsTheorem5_analyticGenus_pos X' hg
    (faltingsModuli_genus_of_hasGenus X' _ hgen') hGaga
  haveI : ∀ w : InfinitePlace K', ConnectedSpace (ComplexRationalPoint X'.C₀ w.embedding) :=
    fun w => faltingsTheorem5_connectedSpace_of_genus X' w (hgX' w)
  exact ⟨faltingsHodge_index_nonpos_index _ X' hgX' hgen' hRes hT4
      (faltingsNormalizationMuArAll_serre detNorm lamΩ lamΩ2) hShift,
    faltingsTheorem5CanonicalSlot_serre X' detNorm lamΩ lamΩ2 hgX' (hGaga K' X')⟩

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **Faltings 1984, Theorem 5(b)** (p. 410), repaired, at the canonical choices (`P`, `A = μ_Ar`,
`ω̂ = K̂`). For `g ≥ 2`, `X` minimal of genus `g` and every positive Arakelov divisor `D`:
`(ω̂, D) ≥ (ω̂, ω̂)/(4g(g − 1)) · deg D_K`.

Hypotheses: the paper's (`hg`, `hgen`, `hmin`, `hD`) and the named citations `hGaga`
(`FaltingsGagaH1UnitAll`), `hSec` (`FaltingsSemistableBaseChangeSections`, p. 410), and Theorem 4's
Rev 8.7 citations `hRes` (`FaltingsResolvedBaseChangeOffTheta`), `hT4`
(`FaltingsTheorem4OnThetaInputsAll`), `hShift` (`FaltingsThetaOffThetaShiftsAll`). -/
theorem faltingsTheorem5b_repaired (hg : 2 ≤ g) (hGaga : FaltingsGagaH1UnitAll)
    (hSec : FaltingsSemistableBaseChangeSections g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hRes : FaltingsResolvedBaseChangeOffTheta g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hT4 : FaltingsTheorem4OnThetaInputsAll g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hShift : FaltingsThetaOffThetaShiftsAll)
    (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hmin : FaltingsModuliMinimal (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X)
    (D : RR.Divisor X.C₀) (hD : FaltingsArakelovPositive D) :
    (actualRRIntersection X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected).pair (faltingsCanonicalOmegaHat X)
        (faltingsCanonicalOmegaHat X) / (4 * (g : ℝ) * ((g : ℝ) - 1)) * faltingsHodgeDeg X D ≤
      (actualRRIntersection X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected).pair (faltingsCanonicalOmegaHat X) D :=
  faltingsTheorem5b _ X hg hmin (faltingsModuliHasGenus_of_genus X _ hgen)
    (faltingsTheorem5CanonicalSlot_serre X detNorm lamΩ lamΩ2
      (faltingsTheorem5_analyticGenus_pos X hg hgen hGaga) (hGaga K X))
    (faltingsTheorem5BaseChange_of_semistableSections hSec)
    (faltingsTheorem5SectionInputs_repaired detNorm lamΩ lamΩ2 hg hGaga hRes hT4 hShift) D hD

set_option maxHeartbeats 4000000 in
/-- **Faltings 1984, Theorem 5(a)** (p. 410), repaired, at the canonical choices: `(ω̂, ω̂) ≥ 0`
for `g ≥ 2`, `X` minimal of genus `g`.

Hypotheses: the paper's (`hg`, `hgen`, `hmin`), the citations of 5(b) (`hGaga`, `hSec`, `hRes`,
`hT4`, `hShift`), and at `X`: `Γb` (`FaltingsGagaCanonicalBase`), `hdict`
(`FaltingsGagaSectionDictionary`), `hreal` (`FaltingsGagaRealGram`), base points `p₀` with `hrep`
(`XSigmaJacobiRepresentationDiv`), `hAbel` (`XSigmaAbelPrincipal`), `hpair`
(`XSigmaPrincipalPairGenerated`), and the standing instance `ConnectedSpace X_w(ℂ)` (as in
`faltingsTheorem5a_final`; derivable from `p₀`: `faltingsTheorem5_connectedSpace`). The proof
is that of `faltingsTheorem5a_closed` with `FaltingsTheorem5BaseChange` taken from `hSec` and the section inputs from `faltingsTheorem5SectionInputs_repaired`. -/
theorem faltingsTheorem5a_repaired (hg : 2 ≤ g) (hGaga : FaltingsGagaH1UnitAll)
    (hSec : FaltingsSemistableBaseChangeSections g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hRes : FaltingsResolvedBaseChangeOffTheta g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hT4 : FaltingsTheorem4OnThetaInputsAll g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hShift : FaltingsThetaOffThetaShiftsAll)
    (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hmin : FaltingsModuliMinimal (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X)
    [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)]
    (Γb : FrcGagaCitation X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
      (faltingsCanonicalA X) X.geomIrred)
    (hdict : FaltingsGagaSectionDictionary Γb) (hreal : FaltingsGagaRealGram Γb)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨p₀ w⟩
      XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth (faltingsCanonicalP X w) X.geomIrred
        (faltingsTheorem5_analyticGenus_pos X hg hgen hGaga w) (X.connected w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (faltingsCanonicalP X w)
        (faltingsTheorem5_analyticGenus_pos X hg hgen hGaga w) (X.connected w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨p₀ w⟩
      XSigmaPrincipalPairGenerated X.C w.embedding X.smooth (faltingsCanonicalP X w) X.geomIrred
        (faltingsTheorem5_analyticGenus_pos X hg hgen hGaga w) (X.connected w) (p₀ w)) :
    0 ≤ (actualRRIntersection X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected).pair (faltingsCanonicalOmegaHat X)
        (faltingsCanonicalOmegaHat X) := by
  set N := faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2 with hN
  have hgw := faltingsTheorem5_analyticGenus_pos X hg hgen hGaga
  have hgen' : FaltingsModuliHasGenus N X g := faltingsModuliHasGenus_of_genus X _ hgen
  have slot : FaltingsTheorem5CanonicalSlot N X :=
    faltingsTheorem5CanonicalSlot_serre X detNorm lamΩ lamΩ2 hgw (hGaga K X)
  have hμ1 : ∀ w, faltingsRRCorMeasure X.C X.smooth (faltingsCanonicalP X) (faltingsCanonicalA X)
      w Set.univ = 1 := by
    intro w
    rw [faltingsCanonicalA_eq X hgw]
    exact frc_muAr_univ X.C X.smooth (faltingsCanonicalP X) X.geomIrred hgw w
  have hlow : ∀ (w : InfinitePlace K) (ν : ComplexFibreAnalyticDivisor X.C₀ w.embedding → ℝ),
      (xSigmaGreenInsertionData X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
        (faltingsCanonicalA X w)
        (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth X.geomIrred)).IsSystem ν →
      ∃ c : ℝ, 0 < c ∧ ∀ E : ComplexFibreAnalyticDivisor X.C₀ w.embedding,
        Module.finrank ℂ ((xSigmaGreenInsertionData X.C₀ w.embedding X.smooth
          (faltingsCanonicalP X w) (faltingsCanonicalA X w)
          (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth X.geomIrred)).L E) = 0 →
        Module.finrank ℂ ((xSigmaGreenInsertionData X.C₀ w.embedding X.smooth
          (faltingsCanonicalP X w) (faltingsCanonicalA X w)
          (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth X.geomIrred)).Ω E) = 0 →
        c ≤ ν E := by
    intro w ν hν
    haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨p₀ w⟩
    have hAw : faltingsCanonicalA X w =
        arakelovMuAr X.C w.embedding X.smooth X.geomIrred (hgw w) := dif_pos (hgw w)
    rw [hAw] at hν ⊢
    exact xSigma_nu_lower_all X.C w.embedding X.smooth (faltingsCanonicalP X w) X.geomIrred (hgw w)
      (X.connected w) (p₀ w)
      (xSigmaJacobiRepresentation_of_div X.C w.embedding X.smooth (faltingsCanonicalP X w)
        X.geomIrred (hgw w) (X.connected w) (p₀ w) (hrep w))
      (xSigmaT1iiGeneral_of_pairGenerated X.C w.embedding X.smooth (faltingsCanonicalP X w)
        X.geomIrred (hgw w) (X.connected w) (p₀ w) (hAbel w) (hpair w)) hν
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  refine faltingsTheorem5a_of_conclusion N X hg hmin hgen' slot
    (faltingsTheorem5BaseChange_of_semistableSections hSec)
    (faltingsTheorem5SectionInputs_repaired detNorm lamΩ lamΩ2 hg hGaga hRes hT4 hShift)
    (fun f => faltingsModuli_horizontalBalance_unconditional N X f) w₀ fun r hr => ?_
  have hdeg : 0 < Zeta.faltingsZetaDegree X.C₀ X.regular X.dim
      (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r).1 := by
    change 0 < faltingsHodgeDeg X (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r)
    have hdegF : faltingsHodgeDeg X (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r) = 0 := by
      simp [faltingsHodgeDeg, finiteGenericDegree, infiniteFibre, includeInfinite]
    rw [faltingsHodgeDeg_add, hdegF, faltingsTheorem5_omega_degree N X slot hgen']
    have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  exact faltingsRRCorollary_closed_of_lowerBound Γb _ hdeg hμ1 hr hgw hdict hreal hlow

end ArithCoh.Faltings.HodgeIndex

#print axioms ArithCoh.Faltings.HodgeIndex.faltingsNormalizationMuArAll_serre
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5_connectedSpace_of_genus
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5BaseChange_of_semistableSections
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5SectionInputs_repaired
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5b_repaired
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5a_repaired
