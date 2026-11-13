import FaltingsNoetherTheorem6
import FaltingsEllipticDelta
import FaltingsEllipticDiscriminantIdentity
import FaltingsEllipticL2Discriminant
import FaltingsTheorem7a

/-! # E09. Faltings' Theorem 7(b) at genus one, inputs as hypotheses (M20d)

Faltings 1984, p. 419 [p✓]: *for a semistable genus-one `X` over `B = Spec R`,
`χ(ω_X) = (1/12) Σ_{v ∈ S} δ_v`, with `δ_v = log(q_v) · #(singular points of F_v)` for finite `v`
and `δ_v = -ε_v log((2π)¹² ‖Δ‖(τ_v))` for infinite `v`, `X_v = C/⟨1, τ_v⟩`.* Proof (decision 12):
on `M̄₁` the differential `(2π)¹² Δ(τ) dz^{⊗12}` gives `O(Δ) ≅ π_*(ω_X)^{⊗12}` (Tate curves), and
the L² norm of `ω` gives the volumes.

## Inputs (hypotheses), by owner

| input | hypothesis | owner |
|---|---|---|
| N02 at `g = 1` + N04: a generic section `s` of `λ₁^{⊗12}`, `ord_v s = #nodes(F_v)` | `M : FaltingsEllipticMumfordInput C lam1` | Deligne session (Tate curve, RP/Deligne/FRR/E09*.lean) |
| the uniformization of `X_w` | `U w : FaltingsEllipticFibreUniformization` (in the δ form, `D w : FaltingsEllipticTorusData`) | Jorgenson session (M20d) |
| at each `w`: `λ₁ ⊗_w ℂ ≅ Γ(X_w, Ω¹)` with the L² metric (T1-N), and `s ↦ (g₂³ − 27g₃²)(⟨1,τ_w⟩) dz^{⊗12}` (the Weierstrass discriminant of `y² = 4x³ − g₂x − g₃`, `dz = dx/y`) | `Ar w : FaltingsEllipticArchimedeanInput` | T1-N (M5d) / Deligne session |
| X02 + T1-N + A06 for `ω` | `hlam1 : lam1.degree = χ(ω̂)` (as in `faltingsNoether_theorem6`) | M5d, M8c, MDel |

Our side, proved here: the algebraic identity `g₂³ − 27g₃² = (2π)¹² Δ(τ)` is imported
(`faltingsEllipticDiscriminantIdentity_proof`, Deligne session, proved); the L² computation
`‖(2π)¹² Δ dz^{⊗12}‖ = (2π)¹² ‖Δ‖(τ)` is `faltingsElliptic_discriminantSection_L2Norm`
(FaltingsEllipticL2Discriminant.lean); the degree of a metrized line by a section is
`faltingsNoether_degree_eq_section` (d4 file). Main results:

* `faltingsElliptic_twelve_degree`: `12 deg λ₁ = Σᶠ_v δ_v + Σ_w ε_w (-log((2π)¹² ‖Δ‖(τ_w)))`;
* `faltingsElliptic_theorem7b`: **Theorem 7(b)**, `χ(ω̂) = (1/12) Σ_v δ_v`;
* `faltingsElliptic_theorem7b_faltingsDelta`: the same with `δ_w = ε_w (δ(X_w) − 4 log 2π)`, by
  Lemma (c) (`faltingsElliptic_faltingsDelta_eq_of_data`): no uniformization parameter `τ_w`
  occurs in this conclusion;
* `faltingsElliptic_theorem7b_of_theorem6`: the Noether route, Theorem 6 (`faltingsNoether_theorem6`)
  at `ω̂ = K_X` plus Theorem 7(a) (`faltingsTheorem7a`, E08, with its named inputs) gives `χ(ω̂) = (1/12)(Σᶠ δ_v + Σ_w δ_w^{Mum})`;
* `faltingsElliptic_mumfordDelta_sum_eq`: both routes together force
  `Σ_w δ_w^{Mum} = Σ_w ε_w (-log((2π)¹² ‖Δ‖(τ_w)))`.

No free field in a conclusion: `M.s` and the fields of `Ar w` (the frame `e_w`, its coefficient,
the form `dz`) do not occur in any conclusion. `τ_w = (U w).τ` occurs in the printed form only
through `‖Δ‖`, which is `SL(2, ℤ)`-invariant (`faltingsEllipticDeltaNorm_smul`), and
`faltingsElliptic_archimedeanTerm_eq_sectionLogNorm` shows it equals `-log ‖s‖_w`, a function of
`lam1` and `s` alone; the δ form has no `τ` at all.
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
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Parshin ArithCoh.Faltings.Noether
open scoped Classical BigOperators TensorProduct Real

namespace ArithCoh.Faltings.Elliptic

variable {K : Type} [Field K] [NumberField K]

/-! ### Tensor powers of metrized fractional lines -/

theorem faltingsElliptic_tensorPower_logMetric (L : ArithCoh.Parshin.MetrizedFractionalLine K) (n : ℕ)
    (w : InfinitePlace K) : (L.tensorPower n).logMetric w = n * L.logMetric w := by
  induction n with
  | zero => simp [ArithCoh.Parshin.MetrizedFractionalLine.tensorPower, ArithCoh.Parshin.MetrizedFractionalLine.unit]
  | succ n ih =>
    rw [ArithCoh.Parshin.MetrizedFractionalLine.tensorPower]
    change (L.tensorPower n).logMetric w + L.logMetric w = _
    rw [ih]
    push_cast
    ring

/-! ### The inputs -/

/-- **N02 at `g = 1` with N04** (consumed form; producer: Deligne session, from the Tate curve
`frrTateCurve`, `frrTate_Δ_eq`, `frrTate_reduction_singular_iff`): Mumford's isomorphism
`O(Δ) ≅ π_*(ω)^{⊗12}` gives a nonzero generic section `s` of `λ₁^{⊗12}`, `λ₁ = λ(π_*ω)`, whose
divisor is the node divisor: `ord_v s = #(singular points of the geometric fibre F_v)`. -/
structure FaltingsEllipticMumfordInput (C : ProjectiveFlatRelativeCurve K)
    (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K) where
  s : K
  s_ne_zero : s ≠ 0
  ord : ∀ v : HeightOneSpectrum (𝓞 K),
    faltingsNoetherSectionOrd (lam1.tensorPower 12) s v = (faltingsNoetherNodeCount C v : ℤ)

/-- **The archimedean identification at `w`** (T1-N with the Deligne section). Given the
uniformization `U` of `X_w` and the partition `P` defining the L² metric:
* `dz` is the uniformization differential (`U.IsDz dz`);
* `frame` is the image of the generic generator `1 ∈ λ₁ ⊗ K` under `λ₁ ⊗_w ℂ ≅ Γ(X_w, Ω¹)`,
  `frame = coeff · dz`;
* `metric` (T1-N): `log ‖1‖_w = log ‖frame‖_{L²}`;
* `section_eq` (Deligne): under `1^{⊗12} ↦ frame^{⊗12}`, `s` maps to the Weierstrass discriminant
  section `(g₂³ − 27 g₃²)(⟨1, τ⟩) dz^{⊗12}`. -/
structure FaltingsEllipticArchimedeanInput {C : ProjectiveFlatRelativeCurve K}
    (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K) (s : K) (w : InfinitePlace K)
    {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
    {A : ComplexFibreSmoothAreaDensity C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf)}
    (P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A) where
  dz : ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth
  isDz : U.IsDz dz
  frame : ComplexFibreUnitCorrectedHolomorphicOneForms C w.embedding hSmooth
  coeff : ℂ
  frame_eq : frame = coeff • dz
  metric : lam1.logMetric w = Real.log (faltingsEllipticL2Norm P frame)
  section_eq : w.embedding s * coeff ^ 12 =
    (ArithCoh.Deligne.FRR.frrTauPeriodPair ⟨U.τ, U.im_pos⟩).g₂ ^ 3 -
      27 * (ArithCoh.Deligne.FRR.frrTauPeriodPair ⟨U.τ, U.im_pos⟩).g₃ ^ 2

section Archimedean

variable {C : ProjectiveFlatRelativeCurve K} {lam1 : ArithCoh.Parshin.MetrizedFractionalLine K} {s : K}
  {w : InfinitePlace K} {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {A : ComplexFibreSmoothAreaDensity C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf)}
  {P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}
  {U : FaltingsEllipticFibreUniformization C w.embedding hSmooth A}

/-- With the discriminant identity (Deligne, proved), `s` is `(2π)¹² Δ(τ) dz^{⊗12}` at `w`. -/
theorem FaltingsEllipticArchimedeanInput.section_eq_delta
    (Ar : FaltingsEllipticArchimedeanInput lam1 s w P U) :
    w.embedding s * Ar.coeff ^ 12 = (2 * π : ℂ) ^ 12 * faltingsEllipticDelta U.τ := by
  rw [Ar.section_eq]
  exact faltingsEllipticDiscriminantIdentity_proof ⟨U.τ, U.im_pos⟩

/-- **`log ‖s‖_w = log((2π)¹² ‖Δ‖(τ_w))`** on `λ₁^{⊗12}`. -/
theorem FaltingsEllipticArchimedeanInput.sectionLogNorm_eq
    (Ar : FaltingsEllipticArchimedeanInput lam1 s w P U) :
    faltingsNoetherSectionLogNorm (lam1.tensorPower 12) s w =
      Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm U.τ) := by
  have h := faltingsElliptic_archimedeanDelta_eq U P Ar.dz Ar.isDz Ar.frame (w.embedding s)
    Ar.coeff Ar.frame_eq Ar.section_eq_delta
  rw [faltingsNoetherSectionLogNorm, faltingsElliptic_tensorPower_logMetric, Ar.metric,
    ← InfinitePlace.norm_embedding_eq w s]
  push_cast
  linarith

/-- The archimedean term of Theorem 7(b) is `-log ‖s‖_w`, a function of `λ₁` and `s` alone. -/
theorem faltingsElliptic_archimedeanTerm_eq_sectionLogNorm
    (Ar : FaltingsEllipticArchimedeanInput lam1 s w P U) :
    -Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm U.τ) =
      -faltingsNoetherSectionLogNorm (lam1.tensorPower 12) s w := by
  rw [Ar.sectionLogNorm_eq]

end Archimedean

/-- `-log((2π)¹² ‖Δ‖(τ)) = (-log ‖Δ‖(τ) − 8 log 2π) − 4 log 2π` (Lemma (c) normalization). -/
theorem faltingsElliptic_log_discriminantNorm {τ : ℂ} (hτ : 0 < τ.im) :
    -Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm τ) =
      (-Real.log (faltingsEllipticDeltaNorm τ) - 8 * Real.log (2 * π)) - 4 * Real.log (2 * π) := by
  have hΔ : 0 < faltingsEllipticDeltaNorm τ := by
    rw [faltingsEllipticDeltaNorm_eq hτ]
    have := faltingsEllipticDelta_ne_zero hτ
    positivity
  rw [Real.log_mul (by positivity) hΔ.ne', Real.log_pow]
  push_cast
  ring

/-! ### The degree identity -/

section Degree

variable {C : ProjectiveFlatRelativeCurve K} {lam1 : ArithCoh.Parshin.MetrizedFractionalLine K}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}
  {P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}

/-- **`12 deg λ₁ = Σ_v δ_v`** (p. 419): `12 deg λ(π_*ω) = Σᶠ_v log q_v · #nodes(F_v) +
Σ_w ε_w (-log((2π)¹² ‖Δ‖(τ_w)))`.
Hypotheses: `M` (N02 at `g = 1`, N04; Deligne), `U` (uniformization; Jorgenson), `Ar` (T1-N and the
Deligne section at each `w`). -/
theorem faltingsElliptic_twelve_degree (M : FaltingsEllipticMumfordInput C lam1)
    (U : ∀ w : InfinitePlace K, FaltingsEllipticFibreUniformization C w.embedding hSmooth (A w))
    (Ar : ∀ w : InfinitePlace K, FaltingsEllipticArchimedeanInput lam1 M.s w (P w) (U w)) :
    12 * lam1.degree =
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C v) +
        ∑ w : InfinitePlace K,
          (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm (U w).τ) := by
  have h := faltingsNoether_degree_eq_section (lam1.tensorPower 12) M.s_ne_zero
  rw [ArithCoh.Parshin.MetrizedFractionalLine.tensorPower_degree] at h
  have hfin : (∑ᶠ v : HeightOneSpectrum (𝓞 K),
      (faltingsNoetherSectionOrd (lam1.tensorPower 12) M.s v : ℝ) *
        Real.log (faltingsNoetherResidueCard v : ℝ)) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C v := by
    refine finsum_congr fun v => ?_
    rw [M.ord v, faltingsNoetherFiniteDelta]
    push_cast
    ring
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) *
      faltingsNoetherSectionLogNorm (lam1.tensorPower 12) M.s w =
      -∑ w : InfinitePlace K,
        (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm (U w).τ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [(Ar w).sectionLogNorm_eq]
    ring
  rw [hfin, hinf] at h
  push_cast at h
  linarith

end Degree

/-! ### Theorem 7(b) -/

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance faltingsEllipticTheorem7bTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding

/-- **Faltings, Theorem 7(b) (p. 419), with its inputs as hypotheses.**
`χ(ω̂) = (1/12) Σ_{v ∈ S} δ_v`, `δ_v = log q_v · #(singular points of F_v)` for finite `v`,
`δ_w = -ε_w log((2π)¹² ‖Δ‖(τ_w))` for infinite `w`.
Hypotheses: `M` (N02 at `g = 1`, N04: Deligne session), `U` (uniformization: Jorgenson session),
`Ar` (T1-N and the Deligne section at each `w`), `hlam1` (X02, T1-N, A06; as in
`faltingsNoether_theorem6`). Context as in `RR.riemannRoch`. -/
theorem faltingsElliptic_theorem7b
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
    (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K)
    (M : FaltingsEllipticMumfordInput C₀ lam1)
    (U : ∀ w : InfinitePlace K, FaltingsEllipticFibreUniformization C₀ w.embedding hSmooth (A w))
    (Ar : ∀ w : InfinitePlace K, FaltingsEllipticArchimedeanInput lam1 M.s w (P w) (U w))
    (hlam1 : lam1.degree =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
          ∑ w : InfinitePlace K,
            (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm (U w).τ)) := by
  rw [← faltingsElliptic_twelve_degree M U Ar, ← hlam1]
  ring

/-- **Theorem 7(b) in terms of Faltings' δ** (Lemma (c), p. 417):
`χ(ω̂) = (1/12)(Σᶠ_v δ_v + Σ_w ε_w (δ(X_w) − 4 log 2π))`. No uniformization parameter occurs in
the conclusion. Hypotheses as in `faltingsElliptic_theorem7b`, with the uniformization given as
`D w : FaltingsEllipticTorusData` (which also identifies the d5 parameters `thetaNorm w`,
`detNorm w` on the torus). -/
theorem faltingsElliptic_theorem7b_faltingsDelta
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
    (thetaNorm : ∀ w : InfinitePlace K,
      (Fin 1 → ComplexRationalPoint C₀ w.embedding) → ComplexRationalPoint C₀ w.embedding → ℝ)
    (detNorm : ∀ w : InfinitePlace K, (Fin 1 → ComplexRationalPoint C₀ w.embedding) → ℝ)
    (lam1 : ArithCoh.Parshin.MetrizedFractionalLine K)
    (M : FaltingsEllipticMumfordInput C₀ lam1)
    (D : ∀ w : InfinitePlace K,
      FaltingsEllipticTorusData C₀ w.embedding hSmooth (A w) (thetaNorm w) (detNorm w))
    (Ar : ∀ w : InfinitePlace K, FaltingsEllipticArchimedeanInput lam1 M.s w (P w) (D w).unif)
    (hlam1 : lam1.degree =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) *
            (faltingsDelta C₀ w.embedding hSmooth (P w) (A w)
                (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) 1
                (thetaNorm w) (detNorm w) - 4 * Real.log (2 * π))) := by
  rw [faltingsElliptic_theorem7b C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI omegaHat lam1 M
    (fun w => (D w).unif) Ar hlam1]
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [faltingsElliptic_log_discriminantNorm (D w).unif.im_pos,
    faltingsElliptic_faltingsDelta_eq_of_data (P := P w)
      (hConnected := complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (D w)]

/-- Theorem 6 (`faltingsNoether_theorem6`, all its hypotheses) with a vanishing self-pairing
`h7a : (ω̂, ω̂) = 0` gives `χ(ω̂) = (1/12)(Σᶠ_v δ_v + Σ_w δ_w^{Mum})`. Used by
`faltingsElliptic_theorem7b_of_theorem6`, where `h7a` is Theorem 7(a). -/
theorem faltingsElliptic_theorem7b_of_theorem6_of_pair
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
        ν0 hν0Hom hν0Pos (omegaHat + omegaHat))
    (h7a : (actualRRIntersection C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)).pair
        omegaHat omegaHat = 0) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0 hν0Hom hν0Pos omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
          ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w) := by
  rw [faltingsNoether_theorem6 C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI omegaHat
    eOmegaHat hκ lam1 lam2 mumfordScalar M hlam1 hlam2, h7a, zero_add]

/-- **The Noether route at `g = 1`**: Theorem 6 (`faltingsNoether_theorem6`) at `ω̂ = K_X` together
with Theorem 7(a) (`faltingsTheorem7a`, E08) gives
`χ(K_X) = (1/12)(Σᶠ_v δ_v + Σ_w δ_w^{Mum})` on a genus-one moduli surface `X`.
Hypotheses: Theorem 6's `eK`, `hκ` (M5ce), `M` (d4), `hlam1`, `hlam2` (X02, T1-N); Theorem 7(a)'s
`hmin` (`FaltingsModuliMinimal`), `hgen` (genus one), `hA02` (`FaltingsTheorem7aCanonicalPrincipal`)
and `hconst` (`FaltingsTheorem7aConstantPrincipal`). -/
theorem faltingsElliptic_theorem7b_of_theorem6
    (N : FaltingsModuliNormalization 1)
    (X : FaltingsModuliSurface K)
    (eK : RR.divisorSheaf X.C₀ X.regular X.dim (frrCanonicalOmegaRel X.C X.regular X.dim) ≅
      omegaAdj X.C)
    (hκ : ∀ D : RR.Divisor X.C₀,
      actualRRLineBundleCanonicalPairing X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
          X.connected (frrCanonicalOmegaRel X.C X.regular X.dim) eK D =
        (faltingsModuliPairing N X).pair D (frrCanonicalOmegaRel X.C X.regular X.dim))
    (lam1 lam2 : ArithCoh.Parshin.MetrizedFractionalLine K) (mumfordScalar : K)
    (M : FaltingsMumfordInput X.C₀ lam1 lam2 mumfordScalar)
    (hlam1 : lam1.degree = faltingsModuliChi N X (frrCanonicalOmegaRel X.C X.regular X.dim))
    (hlam2 : lam2.degree = faltingsModuliChi N X
      (frrCanonicalOmegaRel X.C X.regular X.dim + frrCanonicalOmegaRel X.C X.regular X.dim))
    (hmin : FaltingsModuliMinimal N X) (hgen : FaltingsModuliHasGenus N X 1)
    (hA02 : FaltingsTheorem7aCanonicalPrincipal N X)
    (hconst : FaltingsTheorem7aConstantPrincipal N X) :
    faltingsModuliChi N X (frrCanonicalOmegaRel X.C X.regular X.dim) =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
          ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w) :=
  faltingsElliptic_theorem7b_of_theorem6_of_pair X.C X.regular X.dim X.smooth (N.P K X)
    (N.A K X) (N.ν0 K X) (N.ν0_hom K X) (N.ν0_pos K X) X.geomIrred
    (frrCanonicalOmegaRel X.C X.regular X.dim) eK hκ lam1 lam2 mumfordScalar M hlam1 hlam2
    (faltingsTheorem7a N X hmin hgen hA02 hconst)

/-- **Both routes agree** (summed N14 at `g = 1`): under the hypotheses of the two routes, the
Mumford norm defects sum to the printed archimedean terms,
`Σ_w δ_w^{Mum} = Σ_w ε_w (-log((2π)¹² ‖Δ‖(τ_w)))`. -/
theorem faltingsElliptic_mumfordDelta_sum_eq
    (N : FaltingsModuliNormalization 1)
    (X : FaltingsModuliSurface K)
    (eK : RR.divisorSheaf X.C₀ X.regular X.dim (frrCanonicalOmegaRel X.C X.regular X.dim) ≅
      omegaAdj X.C)
    (hκ : ∀ D : RR.Divisor X.C₀,
      actualRRLineBundleCanonicalPairing X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
          X.connected (frrCanonicalOmegaRel X.C X.regular X.dim) eK D =
        (faltingsModuliPairing N X).pair D (frrCanonicalOmegaRel X.C X.regular X.dim))
    (lam1 lam2 : ArithCoh.Parshin.MetrizedFractionalLine K) (mumfordScalar : K)
    (M : FaltingsMumfordInput X.C₀ lam1 lam2 mumfordScalar)
    (hlam1 : lam1.degree = faltingsModuliChi N X (frrCanonicalOmegaRel X.C X.regular X.dim))
    (hlam2 : lam2.degree = faltingsModuliChi N X
      (frrCanonicalOmegaRel X.C X.regular X.dim + frrCanonicalOmegaRel X.C X.regular X.dim))
    (hmin : FaltingsModuliMinimal N X) (hgen : FaltingsModuliHasGenus N X 1)
    (hA02 : FaltingsTheorem7aCanonicalPrincipal N X)
    (hconst : FaltingsTheorem7aConstantPrincipal N X)
    (M1 : FaltingsEllipticMumfordInput X.C₀ lam1)
    (U : ∀ w : InfinitePlace K, FaltingsEllipticFibreUniformization X.C₀ w.embedding X.smooth
      (N.A K X w))
    (Ar : ∀ w : InfinitePlace K,
      FaltingsEllipticArchimedeanInput lam1 M1.s w (N.P K X w) (U w)) :
    ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w =
      ∑ w : InfinitePlace K,
        (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm (U w).τ) := by
  have h1 := faltingsElliptic_theorem7b_of_theorem6 N X eK hκ lam1 lam2 mumfordScalar M hlam1
    hlam2 hmin hgen hA02 hconst
  have h2 := faltingsElliptic_theorem7b X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
    (N.ν0 K X) (N.ν0_hom K X) (N.ν0_pos K X) X.geomIrred
    (frrCanonicalOmegaRel X.C X.regular X.dim) lam1 M1 U Ar hlam1
  change faltingsModuliChi N X (frrCanonicalOmegaRel X.C X.regular X.dim) = _ at h2
  rw [h1] at h2
  linarith

end ArithCoh.Faltings.Elliptic
