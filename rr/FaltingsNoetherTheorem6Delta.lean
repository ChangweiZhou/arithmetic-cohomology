import FaltingsNoetherTheorem6Printed
import FaltingsDeltaXSigmaSpec

/-! # M7 + D04: Theorem 6 (Noether's formula, p.412) with the concrete `δ(X_w)`

`faltingsCanonicalDetNorm`: the concrete `‖det ω_j(P_k)‖` of D04 (`detNormXSigma`, orthonormal
basis of `Γ(X_w, Ω¹)`, Arakelov residue metric of `G_{μ_Ar}`) at every place, read at genus `g`.
`faltingsCanonicalDeltaSpec`: the D04 instance (`faltingsDeltaSpecXSigma`) at the canonical choices.

**`faltingsNoether_theorem6_delta`**: Theorem 6 as printed at the canonical normalization with this
`detNorm`; `δ(X_w)` is d5's `faltingsDelta`, and it satisfies the p.402 formula at every general
configuration. Neither `δ` nor `detNorm` is a hypothesis any more; the new inputs are the classical
`RiemannClassical` and `RiemannVanishingMult` at each place (Θ lane / Jorgenson session).
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Theta
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier

namespace ArithCoh.Faltings.Noether

local instance faltingsTheorem6DeltaTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsTheorem6DeltaCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsTheorem6DeltaT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

/-- Transport of a p.402 spec along an equality of genera. -/
def FaltingsDeltaSpec.castGenus {K : Type} [Field K] [NumberField K]
    {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
    {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
    {P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)}
    {A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)}
    {hConnected : PreconnectedSpace (ComplexRationalPoint C σ)} {g g' : ℕ} (e : g = g')
    {thetaNorm : (Fin g' → ComplexRationalPoint C σ) → ComplexRationalPoint C σ → ℝ}
    {detNorm : (Fin g' → ComplexRationalPoint C σ) → ℝ}
    (S : FaltingsDeltaSpec C σ hSmooth P A hConnected g' thetaNorm detNorm) :
    FaltingsDeltaSpec C σ hSmooth P A hConnected g
      (fun Pt Q => thetaNorm (Pt ∘ Fin.cast e.symm) Q) (fun Pt => detNorm (Pt ∘ Fin.cast e.symm)) := by
  subst e
  exact S

section Canonical

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **The concrete `‖det ω_j(P_k)‖` on `X_w`** (D04), at genus `g` (`0` if `g(X_w) = 0` or `g`
is not the genus of `X_w`). -/
def faltingsCanonicalDetNorm (g : ℕ) (w : InfinitePlace K) :
    (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ :=
  if h : 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth ∧
      g = genus (complexFibrePartitionHolAtlas X.C₀ w.embedding X.smooth (faltingsCanonicalP X w))
  then fun Pt => detNormXSigma X.C w.embedding X.smooth (faltingsCanonicalP X w) X.geomIrred h.1
    (X.connected w) (Pt ∘ Fin.cast h.2.symm)
  else fun _ => 0

/-- `RiemannVanishingMult` at the base point chosen by `FaltingsCanonicalThetaClassical`. -/
def FaltingsCanonicalThetaVanishing (g : ℕ) (w : InfinitePlace K)
    (h : FaltingsCanonicalThetaClassical X g w) : Prop :=
  haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨h.2.choose⟩
  haveI := X.connected w
  NondegChainMarking.RiemannVanishingMult h.2.choose_spec

/-- **The D04 instance at the canonical choices.** -/
def faltingsCanonicalDeltaSpec (g : ℕ) (w : InfinitePlace K)
    (hg : 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
    (hcl : FaltingsCanonicalThetaClassical X g w)
    (hV : FaltingsCanonicalThetaVanishing X g w hcl) :
    FaltingsDeltaSpec X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w)
      (X.connected w) g (faltingsCanonicalThetaNorm X g w) (faltingsCanonicalDetNorm X g w) := by
  haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨hcl.2.choose⟩
  have S := faltingsDeltaSpecXSigma X.C w.embedding X.smooth (faltingsCanonicalP X w) X.geomIrred hg
    (X.connected w) hcl.2.choose_spec (by exact hV)
  have S' := FaltingsDeltaSpec.castGenus hcl.1 S
  unfold faltingsCanonicalThetaNorm faltingsCanonicalDetNorm faltingsCanonicalA
  rw [dif_pos hcl, dif_pos (⟨hg, hcl.1⟩ : 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth ∧
    g = genus (complexFibrePartitionHolAtlas X.C₀ w.embedding X.smooth (faltingsCanonicalP X w))), dif_pos hg]
  exact S'

end Canonical

set_option maxHeartbeats 1000000 in
/-- **Faltings, Theorem 6 (p.412), as printed, with the concrete `δ(X_w)`.**

There is one constant `c` such that for every semi-stable minimal regular `X/O_K` of genus `g`,
with the classical Riemann inputs `RiemannClassical` (`hRC`) and `RiemannVanishingMult` (`hRV`) at
every place (and the inputs of `faltingsNoether_theorem6_printed`):
`χ(ω̂) = (1/12)((ω̂, ω̂) + Σᶠ_v log q_v · #Sing(F_v) + Σ_w ε_w (δ(X_w) + c))`,
where `δ(X_w) = faltingsModuliDelta` is d5's `faltingsDelta` with the concrete `‖θ‖` and
`‖det ω_j(P_k)‖`; and `δ(X_w)` satisfies Faltings' p.402 identity at every general configuration. -/
theorem faltingsNoether_theorem6_delta {g : ℕ}
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K)
    (hmod : FaltingsModuliInput g (faltingsCanonicalNormalization g
      (fun _ _ _ X w => faltingsCanonicalDetNorm X g w) lamΩ lamΩ2)) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliMinimal (faltingsCanonicalNormalization g
        (fun _ _ _ X w => faltingsCanonicalDetNorm X g w) lamΩ lamΩ2) X →
      ArakelovOmegaMetric.genus X.C = g →
      (∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) →
      ∀ (hRC : ∀ w : InfinitePlace K, FaltingsCanonicalThetaClassical X g w),
      (∀ w : InfinitePlace K, FaltingsCanonicalThetaVanishing X g w (hRC w)) →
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
  obtain ⟨c, hc⟩ := faltingsNoether_theorem6_printed (fun _ _ _ X w => faltingsCanonicalDetNorm X g w)
    lamΩ lamΩ2 hmod
  refine ⟨c, ?_⟩
  intro K _ _ X hmin hgen hGaga hRC hRV hG hGc lam1 lam2 mumfordScalar M hlam1 hlam2
  have hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth :=
    faltingsCanonical_analyticGenus_pos X (le_trans (by norm_num) hmod.two_le) hgen hGaga
  refine ⟨hc K X hmin hgen hGaga hG hGc lam1 lam2 mumfordScalar M hlam1 hlam2,
    fun w Pt Q hgenl => ?_⟩
  exact faltingsDelta_formula (faltingsCanonicalDeltaSpec X g w (hg w) (hRC w) (hRV w)) Pt Q hgenl

end ArithCoh.Faltings.Noether
