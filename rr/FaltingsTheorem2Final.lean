import FaltingsTheorem2Closed
import FaltingsLambdaT1ii

/-! # Theorem 2 on `X_σ` at `G_{μ_Ar}` without the lower bound `hlow`

`rr/FaltingsTheorem2Closed.lean` proves Faltings' Theorem 2 for `O(D)` with the Theorem-1 volume,
assuming `hlow : ν ≥ c` on every divisor `E` with `L(E) = Ω(E) = 0`. D03 gives this bound at the
general divisors `ΣP − Q` (`xSigma_nu_lower_general`). The extension to all such `E` is Faltings'
p.399 argument "`v` comes from a metric on `O(−Θ)` over `Pic_{g−1}`", i.e.

1. every `E` with `h⁰(E) = h¹(E) = 0` is linearly equivalent, by a meromorphic `f` with Green
   norm `|f| = Π G(y, ·)^{N(y)}` (`N = div f`), to a general `ΣP' − Q`
   (Jacobi inversion + Riemann–Roch + genericity + Green's expansion of `log |f|`):
   **`XSigmaJacobiRepresentation`** (named hypothesis);
2. multiplication by such an `f` does not change `ν` on divisors with `L = Ω = 0` (T1-ii for
   arbitrary `f`): **`XSigmaT1iiGeneral`** (named hypothesis).

Neither is available in the tree: the Jacobi inversion of `RiemannClassical` is proved
(`NondegChainMarking.riemannClassical`), but its passage to divisors (`L(E + Q) ∋ f ≠ 0` with the
exact divisor of `f`, genericity of the points of `div f + E + Q`) and Green's expansion of
`log |f|` for MDol's chart functions are not; T1-ii is proved in `rr/FaltingsLambdaT1ii.lean` only
for `div f = (ΣP − Q) − (ΣP' − Q')` with both general (`xSigma_T1ii`, using Abel's theorem as the
named hypothesis `XSigmaAbelPrincipal`), and unconditionally in the form "the defect
`ν(E − div f)/ν(E)` is one constant" (`xSigma_T1ii_ratio_const`).

* **`xSigma_nu_lower_all`**: under 1 and 2, `ν ≥ c > 0` on every `E` with `L(E) = Ω(E) = 0`;
* **`faltingsTheorem2_final`**: Theorem 2 for `O(D)` (`d = deg D`) at `G_{μ_Ar}` for every
  Theorem-1 system `ν`, with `hlow` discharged by `xSigma_nu_lower_all`.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.RelativeCanonical
open ArithCoh.Faltings.Theorem2

namespace ArithCoh.Faltings.Noether

local instance faltingsT2FinalTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsT2FinalCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsT2FinalT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ
local instance faltingsT2FinalMeasurableSpace {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

section Final

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]
  [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S₀" => complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P
local notation "μAr" => arakelovMuAr C σ hSmooth hGI hg
local notation "GAr" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "dAr" => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "θN" p₀ => xSigmaThetaNormPic C.toProjectiveFlatRelativeCurve σ hSmooth P hConnected
  (xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀)
local notation "μ" => complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P (arakelovMuAr C σ hSmooth hGI hg)

/-- **Jacobi inversion for divisors without cohomology** (named hypothesis): every divisor `E` with
`L(E) = Ω(E) = 0` is linearly equivalent to a divisor `ΣP' − Q` in general position, by a
meromorphic function `f` (`div f = N`, `E − N = ΣP' − Q`) with Green norm
`|f| = Π_y G_{μ_Ar}(y, ·)^{N(y)}`. (Classically: for general `Q`, `L(E + Q)` is a line, spanned by
`f`, `div f + E + Q = ΣP'` is general, and `f` is normalized by Green's expansion of `log |f|`.) -/
def XSigmaJacobiRepresentation (p₀ : ComplexRationalPoint C₀ σ) : Prop :=
  ∀ E : ComplexFibreAnalyticDivisor C₀ σ,
    finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth E) = 0 →
    finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth E) = 0 →
    ∃ (N : ComplexFibreAnalyticDivisor C₀ σ) (u : XSigmaUnit C₀ σ hSmooth N),
      u.IsGreenNorm GAr ∧ ∃ (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ)
        (Q : ComplexRationalPoint C₀ σ),
        FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
          (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q ∧
        E - N = ∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1

/-- **T1-ii for every meromorphic `f`** (named hypothesis; Faltings p.396, Theorem 1 (ii)): for
every `f` with Green norm (`div f = N`) and every Theorem-1 system `ν` at `G_{μ_Ar}`,
`ν(E − div f) = ν(E)` whenever `L(E) = Ω(E) = 0`. By `xSigma_T1ii_ratio_const` it suffices to know
this at one such `E` for each `f`; `xSigma_T1ii` proves it when `div f` is a difference of two
general divisors `ΣP − Q` (with Abel's theorem). -/
def XSigmaT1iiGeneral : Prop :=
  ∀ (N : ComplexFibreAnalyticDivisor C₀ σ) (u : XSigmaUnit C₀ σ hSmooth N), u.IsGreenNorm GAr →
    ∀ ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ, (dAr).IsSystem ν →
      ∀ E : ComplexFibreAnalyticDivisor C₀ σ,
        finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth E) = 0 →
        finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth E) = 0 → ν (E - N) = ν E

/-- **`ν ≥ c > 0` on every divisor without cohomology** (the hypothesis `hlow` of Theorem 2), from
D03 at general `ΣP' − Q` (`xSigma_nu_lower_general`), the representation
`XSigmaJacobiRepresentation` and T1-ii (`XSigmaT1iiGeneral`). -/
theorem xSigma_nu_lower_all (p₀ : ComplexRationalPoint C₀ σ)
    (hrep : XSigmaJacobiRepresentation C σ hSmooth P hGI hg hConnected p₀)
    (hT : XSigmaT1iiGeneral C σ hSmooth P hGI hg hConnected)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : ComplexFibreAnalyticDivisor C₀ σ,
      finrank ℂ ((dAr).L E) = 0 → finrank ℂ ((dAr).Ω E) = 0 → c ≤ ν E := by
  obtain ⟨c, hc, hlow⟩ := xSigma_nu_lower_general C σ hSmooth P hGI hg hConnected p₀ hν
  refine ⟨c, hc, fun E hL hΩ => ?_⟩
  obtain ⟨N, u, hu, Pt, Q, hgen, hE⟩ := hrep E hL hΩ
  rw [← hT N u hu ν hν E hL hΩ, hE]
  exact hlow Pt Q hgen

/-- **Faltings' Theorem 2 on `X_σ` at `G_{μ_Ar}`, without `hlow`** (p. 398): for every Theorem-1
system `ν` and `ε > 0` there is `d₀` such that for every divisor `D` with `deg D ≥ d₀` and
`H¹(O(D)) = Ω(D) = 0` and every `L²(μ_Ar)`-orthonormal basis `b` of `Γ(X_σ, O(D))`,
`Vol{f : ∫ ‖f‖² dμ_Ar ≤ 1} ≥ exp(−ε (deg D)²)`, the volume being the Theorem-1 volume.
Hypotheses beyond `rr/FaltingsTheorem2Closed.lean`: `XSigmaJacobiRepresentation` and
`XSigmaT1iiGeneral` (replacing `hlow`). -/
theorem faltingsTheorem2_final (p₀ : ComplexRationalPoint C₀ σ)
    (hrep : XSigmaJacobiRepresentation C σ hSmooth P hGI hg hConnected p₀)
    (hT : XSigmaT1iiGeneral C σ hSmooth P hGI hg hConnected)
    (ε : ℝ) (hε : 0 < ε) {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν) :
    ∃ d₀ : ℕ, ∀ (D : ComplexFibreAnalyticDivisor C₀ σ),
      (d₀ : ℤ) ≤ complexFibreAnalyticDivisorDeg D →
      ∀ (hΩ : finrank ℂ ((dAr).Ω D) = 0) {r : ℕ} (b : Basis (Fin r) ℂ ((dAr).L D))
        (hmem : ∀ j, MemLp (xSigmaUnitary C₀ σ hSmooth P (μAr) hConnected D (b j).val) 2 (μ))
        (hON : FaltingsT2Orthonormal (μ)
          fun j => xSigmaUnitary C₀ σ hSmooth P (μAr) hConnected D (b j).val),
        Real.exp (-(ε * (complexFibreAnalyticDivisorDeg D : ℝ) ^ 2)) ≤
          faltingsT2Volume (μ) (GAr)
            (xSigmaT2Data C₀ σ hSmooth P (μAr) hConnected ν hν D hΩ b hmem hON) := by
  obtain ⟨c, hc, hlow⟩ := xSigma_nu_lower_all C σ hSmooth P hGI hg hConnected p₀ hrep hT hν
  obtain ⟨d₀, h⟩ := faltingsTheorem2_closed_deg C₀ σ hSmooth P (μAr) hConnected hg ε hε c hc
  exact ⟨d₀, fun D hD hΩ r b hmem hON => h D hD ν hν hlow hΩ b hmem hON⟩

end Final

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Noether.xSigma_nu_lower_all
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem2_final
