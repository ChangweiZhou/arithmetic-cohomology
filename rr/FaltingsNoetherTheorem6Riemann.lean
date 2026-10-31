import FaltingsNoetherTheorem6Delta
import RequestProject.Theta.Support.RiemannAssembly

/-! # Theorem 6 (Noether's formula, p.412) without the classical Riemann inputs

The Jorgenson session's assembly (`RequestProject/Theta/Support/RiemannAssembly.lean`) proves
`NondegChainMarking.riemannClassical` (Riemann's theorem, trivial stabiliser of `Θ`, Jacobi
inversion; for every marking and base point, in positive genus) and
`NondegChainMarking.riemannVanishingMult` (Riemann's vanishing theorem with multiplicities).

* `faltingsCanonicalThetaClassical_holds`, `faltingsCanonicalThetaVanishing_holds`: the two
  hypotheses `hRC`, `hRV` of `faltingsNoether_theorem6_delta`, for `g = genus(X_K) ≥ 1` and GAGA
  in degree one (genus comparison `complexFibreAnalyticGenus_eq_theta_genus`; a point of `X_w`
  from positive genus).
* **`faltingsNoether_theorem6_riemann`**: Theorem 6 as printed, with no theta hypotheses.
* **`faltingsDeltaSpecXSigma_riemann`**: the D04 instance `faltingsDeltaSpecXSigma` without the
  `RiemannClassical` / `RiemannVanishingMult` hypotheses.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Theta
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier

namespace ArithCoh.Faltings.Noether

local instance faltingsTheorem6RiemannTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsTheorem6RiemannCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsTheorem6RiemannT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

/-! ### D04 without the classical inputs -/

section MuAr

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

include hg in
/-- `RiemannClassical` for the marking of `X_σ` at any base point, in positive analytic genus. -/
theorem xSigmaMarkingD_riemannClassical
    [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]
    (p₀ : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    haveI := hConnected
    (xSigmaMarkingD C.toProjectiveFlatRelativeCurve σ hSmooth P hConnected).RiemannClassical p₀ := by
  haveI := hConnected
  exact NondegChainMarking.riemannClassical _ p₀ (by
    rw [← complexFibreAnalyticGenus_eq_theta_genus C.toProjectiveFlatRelativeCurve σ hSmooth P]
    exact hg)

/-- **D04 on `X_σ` at `A = μ_Ar`, unconditionally** (Faltings p.402): the instance of d5's
`FaltingsDeltaSpec`, with `RiemannClassical` and `RiemannVanishingMult` discharged by the
Jorgenson assembly. -/
def faltingsDeltaSpecXSigma_riemann
    [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]
    (p₀ : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    FaltingsDeltaSpec C.toProjectiveFlatRelativeCurve σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
      hConnected (genus (complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P))
      (xSigmaThetaNormPic C.toProjectiveFlatRelativeCurve σ hSmooth P hConnected
        (xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀))
      (detNormXSigma C σ hSmooth P hGI hg hConnected) :=
  haveI := hConnected
  faltingsDeltaSpecXSigma C σ hSmooth P hGI hg hConnected
    (xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀)
    (NondegChainMarking.riemannVanishingMult _)

end MuAr

/-! ### The canonical Θ inputs at every place -/

section Canonical

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- GAGA in degree one: `g(X_w) = genus(X_K)`. -/
theorem faltingsCanonical_analyticGenus_eq {g : ℕ}
    (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth)
    (w : InfinitePlace K) : complexFibreAnalyticGenus X.C₀ w.embedding X.smooth = g := by
  have h := arakelovOmegaGenusComparison_of_gagaH1 X.C w.embedding X.smooth
    (arakelovGagaH1UnitFinrank_of_bijective X.C w.embedding X.smooth (hGaga w))
  unfold ArakelovOmegaGenusComparison at h
  rw [← h, hgen]

/-- **`hRC` holds**: the classical Riemann interface at genus `g` on every `X_w`. -/
theorem faltingsCanonicalThetaClassical_holds {g : ℕ} (hg : 1 ≤ g)
    (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth)
    (w : InfinitePlace K) : FaltingsCanonicalThetaClassical X g w := by
  have hpos := faltingsCanonical_analyticGenus_pos X hg hgen hGaga w
  have hne := complexRationalPoint_nonempty_of_genus_pos X.C₀ w.embedding X.smooth hpos
  refine ⟨?_, hne.some, ?_⟩
  · rw [← complexFibreAnalyticGenus_eq_theta_genus X.C₀ w.embedding X.smooth
      (faltingsCanonicalP X w), faltingsCanonical_analyticGenus_eq X hgen hGaga w]
  · haveI := X.connected w
    exact NondegChainMarking.riemannClassical _ _ (by
      rw [← complexFibreAnalyticGenus_eq_theta_genus X.C₀ w.embedding X.smooth
        (faltingsCanonicalP X w)]
      exact hpos)

/-- **`hRV` holds**: Riemann vanishing with multiplicities at the chosen base point. -/
theorem faltingsCanonicalThetaVanishing_holds {g : ℕ} (w : InfinitePlace K)
    (h : FaltingsCanonicalThetaClassical X g w) : FaltingsCanonicalThetaVanishing X g w h := by
  haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨h.2.choose⟩
  haveI := X.connected w
  exact NondegChainMarking.riemannVanishingMult _

end Canonical

set_option maxHeartbeats 1000000 in
/-- **Faltings, Theorem 6 (p.412), as printed, with the concrete `δ(X_w)` and no Θ hypotheses.**

There is one constant `c` such that for every semi-stable minimal regular `X/O_K` of genus `g`
(and the inputs of `faltingsNoether_theorem6_printed`):
`χ(ω̂) = (1/12)((ω̂, ω̂) + Σᶠ_v log q_v · #Sing(F_v) + Σ_w ε_w (δ(X_w) + c))`,
where `δ(X_w) = faltingsModuliDelta` is d5's `faltingsDelta` with the concrete `‖θ‖` and
`‖det ω_j(P_k)‖`; and `δ(X_w)` satisfies Faltings' p.402 identity at every general configuration.
`RiemannClassical` and `RiemannVanishingMult` are discharged by the Jorgenson assembly. -/
theorem faltingsNoether_theorem6_riemann {g : ℕ}
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K)
    (hmod : FaltingsModuliInput g (faltingsCanonicalNormalization g
      (fun _ _ _ X w => faltingsCanonicalDetNorm X g w) lamΩ lamΩ2)) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliMinimal (faltingsCanonicalNormalization g
        (fun _ _ _ X w => faltingsCanonicalDetNorm X g w) lamΩ lamΩ2) X →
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
        lam1.degree = faltingsModuliChi (faltingsCanonicalNormalization g
          (fun _ _ _ X w => faltingsCanonicalDetNorm X g w) lamΩ lamΩ2) X
          (faltingsCanonicalOmegaHat X) →
        lam2.degree = faltingsModuliChi (faltingsCanonicalNormalization g
          (fun _ _ _ X w => faltingsCanonicalDetNorm X g w) lamΩ lamΩ2) X
          (faltingsCanonicalOmegaHat X + faltingsCanonicalOmegaHat X) →
        (faltingsModuliChi (faltingsCanonicalNormalization g
            (fun _ _ _ X w => faltingsCanonicalDetNorm X g w) lamΩ lamΩ2) X
            (faltingsCanonicalOmegaHat X) =
          (1 / 12 : ℝ) *
            ((faltingsModuliPairing (faltingsCanonicalNormalization g
                (fun _ _ _ X w => faltingsCanonicalDetNorm X g w) lamΩ lamΩ2) X).pair
                (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) +
              ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
                ∑ w : InfinitePlace K, (w.mult : ℝ) *
                  (faltingsModuliDelta (faltingsCanonicalNormalization g
                    (fun _ _ _ X w => faltingsCanonicalDetNorm X g w) lamΩ lamΩ2) X w + c)))) ∧
        ∀ (w : InfinitePlace K) (Pt : Fin g → ComplexRationalPoint X.C₀ w.embedding)
          (Q : ComplexRationalPoint X.C₀ w.embedding),
          FaltingsDeltaGeneral X.C₀ w.embedding g (faltingsCanonicalThetaNorm X g w)
            (faltingsCanonicalDetNorm X g w) Pt Q →
          faltingsCanonicalThetaNorm X g w Pt Q =
            Real.exp (-faltingsModuliDelta (faltingsCanonicalNormalization g
                (fun _ _ _ X w => faltingsCanonicalDetNorm X g w) lamΩ lamΩ2) X w / 8) *
              faltingsDeltaRatio X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
                (faltingsCanonicalA X w) (X.connected w) g (faltingsCanonicalDetNorm X g w) Pt Q := by
  obtain ⟨c, hc⟩ := faltingsNoether_theorem6_delta lamΩ lamΩ2 hmod
  refine ⟨c, fun K _ _ X hmin hgen hGaga => ?_⟩
  have hRC := faltingsCanonicalThetaClassical_holds X (le_trans (by norm_num) hmod.two_le) hgen hGaga
  exact hc K X hmin hgen hGaga hRC (fun w => faltingsCanonicalThetaVanishing_holds X w (hRC w))

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Noether.faltingsCanonicalThetaClassical_holds
#print axioms ArithCoh.Faltings.Noether.faltingsCanonicalThetaVanishing_holds
#print axioms ArithCoh.Faltings.Noether.faltingsDeltaSpecXSigma_riemann
#print axioms ArithCoh.Faltings.Noether.faltingsNoether_theorem6_riemann
