import FaltingsIfaceMumford
import FaltingsRRPublicNames

/-! # N03. Faltings' Theorem 6 (Noether's formula), as printed, inputs as hypotheses (M16)

Faltings 1984, p.412 [p✓]: *Suppose `p : X → B = Spec R` is a semi-stable regular curve.
Then `χ(ω_X) = (1/12)(⟨ω_X, ω_X⟩ + δ)`, where `δ = Σ_{v ∈ S} δ_v`,
`δ_v = log(q_v) · (number of singular points of F_v)` for finite `v`, and
`δ_v = ε_v · (some invariant of the Riemann surface X_v)` for infinite `v`
(`ε_v = 1, 2` for `K_v = ℝ, ℂ`).*

`faltingsNoether_theorem6` states and proves this from the paper's own inputs (p.411 and
roadmap M7), each a hypothesis:

| input | hypothesis | discharged by |
|---|---|---|
| N02 Mumford isomorphism | `M : FaltingsMumfordInput C₀ lam1 lam2 μ` (d4) | permanent for g ≥ 2 (Deligne session) |
| X02 + T1-N + A06 for `ω` | `hlam1 : lam1.degree = χ(ω̂)` | M5d, M8c, MDel |
| X02 + T1-N for `ω^{⊗2}` | `hlam2 : lam2.degree = χ(ω̂ + ω̂)` | M5d, M8c |
| M5ce (κ_ω = (·, ω̂) at μ_Ar) | `hκ : ∀ D, κ_ω(D) = (D, ω̂)` | M5ce |

Everything else is built: `χ` is the Green–Haar Euler characteristic `actualRRGreenHaarChi`,
`(·,·)` is `actualRRIntersection`, R00 is `RR.riemannRoch`, and δ is built from the
concrete node count (`faltingsNoetherFiniteDelta`) and the Mumford norm defect
(`faltingsNoetherInfiniteDelta`). ω̂ is any divisor `omegaHat` with
`eOmegaHat : O(omegaHat) ≅ omegaAdj C`; its infinite part carries the Arakelov metric,
which is what `hκ` (M5ce) expresses.

Semi-stability is not a separate hypothesis: it is the producer's hypothesis for `M` (the
Deligne session owns it); without it `M.ord` cannot hold.

What this statement does not yet say: that `δ_w / ε_w = mumfordNormDefect M w` is an
invariant of the Riemann surface `X_w` alone. That is the canonicity of `μ` (d4 `isMumford`,
Deligne session) together with T1-i; its identification with §3's δ(X) is N14.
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
open ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Parshin
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.Noether

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance faltingsNoetherTheorem6Topology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding

/-- **Faltings, Theorem 6 (p.412), with its inputs as hypotheses.**
`χ(ω̂) = (1/12)((ω̂, ω̂) + δ)`, `δ = Σᶠ_v δ_v + Σ_w δ_w` with
`δ_v = log q_v · #(singular points of the geometric fibre F_v)` and
`δ_w = ε_w · (-log ‖s‖_w)` for the Mumford section `s` of `M`.

Hypotheses (conditional theorem, rule (f)7): `M` (N02, d4), `hlam1`, `hlam2` (X02, T1-N,
A06: the λ-lines carry the Theorem-1 metric and their degrees are the χ's), `hκ` (M5ce).
Context: `hregular`, `hdim`, `hSmooth`, `P`, `A`, `ν0`, `hν0Hom`, `hν0Pos`, `hGI` as in
`RR.riemannRoch`. -/
theorem faltingsNoether_theorem6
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
    (omegaHat : RR.Divisor C₀)
    (eOmegaHat : RR.divisorSheaf C₀ hregular hdim omegaHat ≅ omegaAdj C)
    (hκ : ∀ D : RR.Divisor C₀,
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
          omegaHat eOmegaHat D =
        (actualRRIntersection C₀ hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)).pair
          D omegaHat)
    (lam1 lam2 : ArithCoh.Parshin.MetrizedFractionalLine K) (mumfordScalar : K)
    (M : FaltingsMumfordInput C₀ lam1 lam2 mumfordScalar)
    (hlam1 : lam1.degree =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat)
    (hlam2 : lam2.degree =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos (omegaHat + omegaHat)) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat =
      (1 / 12 : ℝ) *
        ((actualRRIntersection C₀ hregular hdim hSmooth P A
            (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)).pair
            omegaHat omegaHat +
          ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
            ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w)) := by
  set I := actualRRIntersection C₀ hregular hdim hSmooth P A
    (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) with hI
  have rr := RR.riemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omegaHat eOmegaHat hGI
  have h1 := rr omegaHat
  have h2 := rr (omegaHat + omegaHat)
  rw [hκ] at h1 h2
  rw [← hI] at h1 h2
  have hadd : I.pair (omegaHat + omegaHat) (omegaHat + omegaHat) =
      4 * I.pair omegaHat omegaHat := by
    rw [I.add_right, I.add_left]
    ring
  have hadd' : I.pair (omegaHat + omegaHat) omegaHat = 2 * I.pair omegaHat omegaHat := by
    rw [I.add_left]
    ring
  rw [hadd, hadd'] at h2
  have hM := M.degree_eq_delta
  rw [hlam1, hlam2] at hM
  linarith

end ArithCoh.Faltings.Noether
