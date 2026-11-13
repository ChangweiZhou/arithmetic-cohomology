import FaltingsTheorem4Theta

/-! # Faltings 1984, Theorem 4(c),(d) without the Faltings-own on-`Θ` input `FaltingsThetaOnTheta`

Faltings, *Calculus on arithmetic surfaces*, pp. 396–397, 401, 408–410. Roadmap Rev 8.6.
rr/FaltingsTheorem4Theta.lean proves H06 off `Θ` EXACTLY (`faltingsModuliChi_offTheta`) and needs, for
the points of `P` on `Θ` (`H⁰(X_K, O(E)) ≠ 0`), the Faltings-own input `FaltingsThetaOnTheta`
(continuity across `Θ` of the Theorem-1 metric on `λ` over `Pic^{g−1}(X_w)`).

## (a) The Theorem-1 metric on `Θ` is explicit (per place; proved)
`nu_onTheta_insertion`: Theorem 1 (ii) twice (`E → E + P → E + P − Q`) and ingredient 1 at the
off-`Θ` divisor `E + P − Q` give, for EVERY `E` (on `Θ` or not) and all points `P, Q` with
`L(E + P − Q) = Ω(E + P − Q) = 0`,
`ν(E) · ι(E + P, P) · ‖θ‖(E + P − Q) = ι(E + P, Q) · exp(−δ/8)`
(`ι = insFactor`: the Arakelov–Green insertion factors). This is the archimedean on-`Θ` metric of
Faltings p. 396–397 without a line bundle over `Pic^{g−1}`.

## (b) Why the on-`Θ` input cannot simply be deleted
The theta datum `T` is free data; off `Θ` its height is pinned by `FaltingsThetaConcreteWeil`, on
`Θ` only by `FaltingsThetaOnTheta`. If every point of `P(K)` lies on `Θ` (e.g. bielliptic genus 3
with `Pic²(X_K)(K) ⊂ π^*Pic¹(E)(K) ⊂ W₂ = Θ`), doubling `T.neronTate` and `T.thetaHeight` keeps
H05, H07 and `FaltingsThetaConcreteWeil` (vacuous) but changes the conclusion of 4(c). So with
`T` free, SOME input pinning `T` at on-`Θ` points is logically necessary for the rows as stated;
(a) does not provide one, since a Weil height at a point ON its divisor is not a sum of local
terms (it needs the line bundle `λ ≅ O(−Θ)` over `Pic^{g−1}`, or a move over a finite extension).

## (c) The rows without `FaltingsThetaOnTheta` (proved, under an off-`Θ` base point)
Theorem 4 only needs the `n²`-coefficient of `χ(E + nD)`, which by the built Riemann–Roch is
`(D, D)/2` for every `E` (`chi_translate`). It is therefore enough to know H06 at INFINITELY MANY
`n` for ONE base `E₀`, and those `n` can be taken off `Θ`:
* **`FaltingsThetaOffThetaShifts X`** (classical; elementary algebraic geometry): if `O(E)` is off
  `Θ` and `deg D = 0`, then `O(E + nD)` is off `Θ` for infinitely many `n ∈ ℕ`. Proof: the Zariski
  closure `Z` of `{n[D] : n ≥ M}` in `Jac(X_K)` satisfies `[D] + Z = Z` (Noetherian descending chain
  of the closed sets `k[D] + Z`), so `0 ∈ Z`; if `E + n D ∈ Θ` for all `n ≥ M`, then
  `E ∈ E + Z ⊆ Θ` (Θ closed), a contradiction. (`Θ = W_{g−1}`, base change of `H⁰` is flat.)
* **`FaltingsThetaOffThetaBase T`** (hypothesis on `X`, strengthening H05's `exists_base`): some
  `E₀ ∈ P`, `deg E₀ = g − 1`, has `H⁰(X_K, O(E₀)) = H¹ = 0`. It FAILS exactly when `P(K) ⊂ Θ`, and
  then the new rows are vacuous (as the old rows are when `Pic^{g−1}(X_K)(K) = ∅`); Faltings passes
  to a finite extension of `K` in both situations.
Then `pair_self_of_offThetaBase` gives `(D, D) = −2[K:ℚ]·ĥ(O(D))` from the exact off-`Θ` formula,
`FaltingsThetaConcreteWeil` and H07 along `E₀ + nD` at the off-`Θ` `n`, and
`chiTheta_h07_of_offThetaBase` transfers H07 to the theta datum `T.chiTheta c` read off `χ`, for
EVERY base `E ∈ P` (on `Θ` or not), so the closed theorems apply.

Final rows (`…_onTheta`): Theorem 4(c), radical, last assertion, H11, 4(d). Citations: `Γb`, per
place Jacobi inversion, Abel, pair generation; `T` with H05, H07 (+ H12 for 4(d));
`FaltingsThetaConcreteWeil` (classical); `FaltingsThetaOffThetaShifts` (classical); hypothesis
`FaltingsThetaOffThetaBase T`. No `FaltingsThetaOnTheta`, no `FaltingsThetaFamilyWeilHeight`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.SerreLambda ArithCoh.DRR
open ArithCoh.SheafCoh ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.Lambda.RGamma ArithCoh.Faltings.Theorem2
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.Theta4

local instance theta4OnFibreTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

section Fibre

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "dAr" => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "δAr" p₀ => FaltingsDeltaSpec.delta
  (faltingsDeltaSpecXSigma_riemann C σ hSmooth P hGI hg hConnected p₀)

/-- **The Theorem-1 metric at a divisor on `Θ`, explicitly** (Theorem 1 (ii) twice + ingredient 1):
for every `E` and points `Pp, Q` with `L(E + Pp − Q) = Ω(E + Pp − Q) = 0`,
`ν(E) · ι(E + Pp, Pp) · ‖θ‖(E + Pp − Q) = ι(E + Pp, Q) · exp(−δ/8)`, `ι` the insertion factors. -/
theorem nu_onTheta_insertion (p₀ : ComplexRationalPoint C₀ σ)
    (hrep : XSigmaJacobiRepresentationDiv C σ hSmooth P hGI hg hConnected p₀)
    (hAbel : XSigmaAbelPrincipal C σ hSmooth P hg hConnected p₀)
    (hpair : XSigmaPrincipalPairGenerated C σ hSmooth P hGI hg hConnected p₀)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν) (E : ComplexFibreAnalyticDivisor C₀ σ)
    (Pp Q : ComplexRationalPoint C₀ σ)
    (hL : finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth
      (E + Finsupp.single Pp 1 - Finsupp.single Q 1)) = 0)
    (hΩ : finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth
      (E + Finsupp.single Pp 1 - Finsupp.single Q 1)) = 0) :
    ν E * (dAr).insFactor (E + Finsupp.single Pp 1) Pp *
        thetaNormAt C σ hSmooth P hGI hg hConnected p₀
          (E + Finsupp.single Pp 1 - Finsupp.single Q 1) =
      (dAr).insFactor (E + Finsupp.single Pp 1) Q * Real.exp (-(δAr p₀) / 8) := by
  have h1 := hν.step (E + Finsupp.single Pp 1) Pp
  have hs : subPt (E + Finsupp.single Pp 1) Pp = E := by simp [subPt]
  rw [hs] at h1
  have h2 := hν.step (E + Finsupp.single Pp 1) Q
  have h3 := nu_mul_thetaNormAt C σ hSmooth P hGI hg hConnected p₀ hrep hAbel hpair hν hnorm
    (E + Finsupp.single Pp 1 - Finsupp.single Q 1) hL hΩ
  change ν (subPt (E + Finsupp.single Pp 1) Q) * _ = _ at h3
  calc ν E * (dAr).insFactor (E + Finsupp.single Pp 1) Pp *
        thetaNormAt C σ hSmooth P hGI hg hConnected p₀
          (E + Finsupp.single Pp 1 - Finsupp.single Q 1)
      = ν (E + Finsupp.single Pp 1) * thetaNormAt C σ hSmooth P hGI hg hConnected p₀
          (E + Finsupp.single Pp 1 - Finsupp.single Q 1) := by rw [h1]; ring
    _ = (dAr).insFactor (E + Finsupp.single Pp 1) Q *
          (ν (subPt (E + Finsupp.single Pp 1) Q) * thetaNormAt C σ hSmooth P hGI hg hConnected p₀
            (E + Finsupp.single Pp 1 - Finsupp.single Q 1)) := by rw [h2]; ring
    _ = _ := by rw [h3]

end Fibre

/-! ### The moduli surface: Theorem 4 from H06 at infinitely many off-`Θ` points -/

section Moduli

open ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)
  (hgX : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
  [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)]

local notation "μArX" => fun (w : InfinitePlace K) => arakelovMuAr X.C (InfinitePlace.embedding w)
  X.smooth X.geomIrred (hgX w)
local notation "hConX" w => complexRationalPoint_preconnected X.C₀ (InfinitePlace.embedding w)
  X.smooth X.geomIrred

/-- **Classical citation (elementary algebraic geometry on `Jac(X_K)`)**: if `O(E)` lies off `Θ`
(`H⁰(X_K, O(E)) = H¹(X_K, O(E)) = 0`) and `deg D_K = 0`, then `O(E + nD)` lies off `Θ` for
infinitely many `n ∈ ℕ`. (The closure `Z` of `{n[D] : n ≥ M}` is stable under `+[D]`, hence
contains `0`; `E + Z ⊆ Θ` would put `E` on `Θ`.) -/
def FaltingsThetaOffThetaShifts : Prop :=
  ∀ E D : RR.Divisor X.C₀, OffTheta X.C X.regular X.dim E → faltingsHodgeDeg X D = 0 →
    ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ OffTheta X.C X.regular X.dim (E + n • D)

/-- **Off-`Θ` base point** (hypothesis on `X`, strengthening H05's `exists_base`): some
`E₀ ∈ P` of degree `g − 1` has `H⁰(X_K, O(E₀)) = H¹(X_K, O(E₀)) = 0`. False iff `P(K) ⊂ Θ`. -/
def FaltingsThetaOffThetaBase (T : FaltingsHodgeThetaData N X) : Prop :=
  ∃ E₀ : RR.Divisor X.C₀, faltingsHodgeDeg X E₀ = (g : ℝ) - 1 ∧ T.InP E₀ ∧
    OffTheta X.C X.regular X.dim E₀

/-- A quadratic `a n² + b n + c` bounded by `C (n + 1)` at infinitely many `n` has `a = 0`. -/
theorem quadCoeff_zero_of_frequently (a b c C : ℝ)
    (h : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ |a * (n : ℝ) ^ 2 + b * n + c| ≤ C * ((n : ℝ) + 1)) :
    a = 0 := by
  by_contra ha
  have hapos : 0 < |a| := abs_pos.mpr ha
  set S : ℝ := |b| + |c| + 2 * |C|
  obtain ⟨M, hM⟩ := exists_nat_gt (S / |a| + 1)
  obtain ⟨n, hMn, hn⟩ := h M
  have hMn' : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 ≤ S / |a| := div_nonneg (by positivity) hapos.le
    linarith
  have han : S < |a| * n := by
    have : S / |a| < n := by linarith
    rw [div_lt_iff₀ hapos] at this
    linarith
  have hsq : |a * (n : ℝ) ^ 2| ≤ |a * (n : ℝ) ^ 2 + b * n + c| + |b * n| + |c| := by
    have := abs_sub (a * (n : ℝ) ^ 2 + b * n + c) (b * n + c)
    have h2 := abs_add_le (b * (n : ℝ)) c
    have he : a * (n : ℝ) ^ 2 + b * n + c - (b * n + c) = a * (n : ℝ) ^ 2 := by ring
    rw [he] at this
    linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2), abs_mul,
    abs_of_nonneg hn0] at hsq
  have hC : C * ((n : ℝ) + 1) ≤ 2 * |C| * n := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
    nlinarith [abs_nonneg C]
  have hc : |c| ≤ |c| * n := by nlinarith [abs_nonneg c]
  have : |a| * (n : ℝ) ^ 2 ≤ S * n := by
    simp only [S]; nlinarith
  have : S * n < |a| * n * n := mul_lt_mul_of_pos_right han (by linarith)
  nlinarith

omit [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)] in
/-- **Riemann–Roch along `E + nD`** (built RR, `κ_ω` additive):
`χ(E + nD) = χ(E) + n((E, D) − κ_ω(D)/2) + n²(D, D)/2`. -/
theorem chi_translate (E D : RR.Divisor X.C₀) (n : ℕ) :
    faltingsModuliChi N X (E + n • D) =
      faltingsModuliChi N X E +
        (n : ℝ) * ((faltingsModuliPairing N X).pair E D - faltingsHodgeKappa N X D / 2) +
        (n : ℝ) ^ 2 * (faltingsModuliPairing N X).pair D D / 2 := by
  rw [faltingsHodge_riemannRoch N X (E + n • D), faltingsHodge_riemannRoch N X E,
    faltingsHodge_kappa_translate]
  have hq := rrQuadratic_translate_nsmul (faltingsModuliPairing N X) 0 E D
    (faltingsModuliChi N X 0) n
  simp only [rrQuadratic, sub_zero, AdditiveIntersection.zero_right] at hq
  linarith

omit [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)] in
/-- **Theorem 4(c) from H06 at infinitely many off-`Θ` points of one line** (abstract form): an
exact off-`Θ` formula `χ = c₁ − [K:ℚ]·h`, the Weil comparison of `h` with `T` off `Θ`, H05, H07,
the classical off-`Θ` shifts and an off-`Θ` base point give `(D, D) = −2[K:ℚ]·ĥ(O(D))`. -/
theorem pair_self_of_offThetaBase (T : FaltingsHodgeThetaData N X)
    (h : RR.Divisor X.C₀ → ℝ) (c₁ : ℝ)
    (hoff : ∀ E : RR.Divisor X.C₀, OffTheta X.C X.regular X.dim E →
      faltingsModuliChi N X E = c₁ - (Module.finrank ℚ K : ℝ) * h E)
    (hKM : FaltingsThetaConcreteWeil N X T h)
    (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hShift : FaltingsThetaOffThetaShifts X) (hBase : FaltingsThetaOffThetaBase N X T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D =
      -2 * (Module.finrank ℚ K : ℝ) * T.neronTate (faltingsHodgeCls N X D) := by
  obtain ⟨E₀, hE₀, hP₀, hO₀⟩ := hBase
  obtain ⟨B₁, hB₁⟩ := hKM
  obtain ⟨B₂, hB₂⟩ := h07.quadratic_part E₀ D hE₀ hP₀ hD hdeg
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd_def
  have hd : 0 < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  set nt := T.neronTate (faltingsHodgeCls N X D)
  set p := (faltingsModuliPairing N X).pair D D
  set β := (faltingsModuliPairing N X).pair E₀ D - faltingsHodgeKappa N X D / 2
  have key : p / 2 + d * nt = 0 := by
    refine quadCoeff_zero_of_frequently (p / 2 + d * nt) β (faltingsModuliChi N X E₀ - c₁)
      (d * (|B₁| + |B₂|)) fun M => ?_
    obtain ⟨n, hMn, hOn⟩ := hShift E₀ D hO₀ hdeg M
    refine ⟨n, hMn, ?_⟩
    have hdegn : faltingsHodgeDeg X (E₀ + n • D) = (g : ℝ) - 1 := by
      rw [faltingsHodgeDeg_add, faltingsHodgeDeg_nsmul, hdeg, mul_zero, add_zero, hE₀]
    have hPn := h05.section_mem E₀ D hE₀ hP₀ hD hdeg n
    have hchi := hoff (E₀ + n • D) hOn
    have htr := chi_translate N X E₀ D n
    have h1 := abs_le.mp ((hB₁ (E₀ + n • D) hdegn hPn hOn).trans (le_abs_self B₁))
    have h2 := abs_le.mp ((hB₂ n).trans (mul_le_mul_of_nonneg_right (le_abs_self B₂)
      (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)))
    set u := h (E₀ + n • D) - T.thetaHeight (T.pt (E₀ + n • D))
    set v := T.thetaHeight (T.pt (E₀ + n • D)) - (n : ℝ) ^ 2 * nt
    have heq : (p / 2 + d * nt) * (n : ℝ) ^ 2 + β * n + (faltingsModuliChi N X E₀ - c₁) =
        -(d * u) - d * v := by
      simp only [u, v]
      linear_combination hchi - htr
    rw [heq]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hB1 : 0 ≤ |B₁| := abs_nonneg _
    have hB2 : 0 ≤ |B₂| := abs_nonneg _
    have hu1 : d * u ≤ d * (|B₁| * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hd.le
    have hu2 : -(d * (|B₁| * ((n : ℝ) + 1))) ≤ d * u := by
      have := mul_le_mul_of_nonneg_left (by nlinarith : -(|B₁| * ((n : ℝ) + 1)) ≤ u) hd.le
      linarith
    have hv1 : d * v ≤ d * (|B₂| * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h2.2 hd.le
    have hv2 : -(d * (|B₂| * ((n : ℝ) + 1))) ≤ d * v := by
      have := mul_le_mul_of_nonneg_left h2.1 hd.le
      linarith
    rw [abs_le]
    constructor <;> nlinarith
  linarith

omit [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)] in
/-- **H07 for the theta datum read off `χ`**, from the identity `(D, D) = −2[K:ℚ]ĥ(D)` (for
`D ⟂ V`, `deg D = 0`) and Riemann–Roch along `E + nD`, for EVERY base `E` (on `Θ` or not). -/
theorem chiTheta_h07_of_pairSelf (T : FaltingsHodgeThetaData N X) (h07 : FaltingsHodgeNeronTate T)
    (hpp : ∀ D : RR.Divisor X.C₀, FaltingsHodgePerp N X D → faltingsHodgeDeg X D = 0 →
      (faltingsModuliPairing N X).pair D D =
        -2 * (Module.finrank ℚ K : ℝ) * T.neronTate (faltingsHodgeCls N X D))
    (c : ℝ) : FaltingsHodgeNeronTate (T.chiTheta c) := by
  refine ⟨fun E D _ _ hD hdeg => ?_, h07.nonneg, h07.eq_zero_iff, h07.posDef⟩
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd_def
  have hd : 0 < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  set β := (faltingsModuliPairing N X).pair E D - faltingsHodgeKappa N X D / 2
  have hp := hpp D hD hdeg
  refine ⟨(|c - faltingsModuliChi N X E| + |β|) / d, fun n => ?_⟩
  change |(c - faltingsModuliChi N X (E + n • D)) / d -
    (n : ℝ) ^ 2 * T.neronTate (faltingsHodgeCls N X D)| ≤ _
  rw [chi_translate N X E D n, hp]
  have heq : (c - (faltingsModuliChi N X E + (n : ℝ) * β +
      (n : ℝ) ^ 2 * (-2 * d * T.neronTate (faltingsHodgeCls N X D)) / 2)) / d -
      (n : ℝ) ^ 2 * T.neronTate (faltingsHodgeCls N X D) =
      (c - faltingsModuliChi N X E - (n : ℝ) * β) / d := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hd, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := abs_sub (c - faltingsModuliChi N X E) ((n : ℝ) * β)
  rw [abs_mul, abs_of_nonneg hn0] at h1
  nlinarith [abs_nonneg (c - faltingsModuliChi N X E), abs_nonneg β]

/-- **Theorem 4(c) without `FaltingsThetaOnTheta`** (p. 408–409): for `D ⟂ V_v` (all `v`),
`deg D = 0`: `(D, D) = −2[K:ℚ]·ĥ(O(D))`. -/
theorem faltingsHodge_theorem4c_onTheta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hShift : FaltingsThetaOffThetaShifts X) (hBase : FaltingsThetaOffThetaBase N X T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D =
      -2 * (Module.finrank ℚ K : ℝ) * T.neronTate (faltingsHodgeCls N X D) :=
  pair_self_of_offThetaBase N X T _ _
    (fun E hE => faltingsModuliChi_offTheta N X hgX hA Γb p₀ hrep hAbel hpair E hE) hKM h05 h07
    hShift hBase D hD hdeg

/-- H07 for `T.chiTheta c` from the reduced citation set (no on-`Θ` input). -/
theorem chiTheta_h07_onTheta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hShift : FaltingsThetaOffThetaShifts X) (hBase : FaltingsThetaOffThetaBase N X T) (c : ℝ) :
    FaltingsHodgeNeronTate (T.chiTheta c) :=
  chiTheta_h07_of_pairSelf N X T h07 (fun D hD hdeg =>
    faltingsHodge_theorem4c_onTheta N X hgX hA Γb p₀ hrep hAbel hpair T h05 h07 hKM hShift hBase
      D hD hdeg) c

/-- Theorem 4(c), radical, without `FaltingsThetaOnTheta`: for `D ⟂ V`, `(D, D) = 0` iff `O(D)`
is torsion. -/
theorem faltingsHodge_perp_square_zero_iff_onTheta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hShift : FaltingsThetaOffThetaShifts X) (hBase : FaltingsThetaOffThetaBase N X T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D = 0 ↔ IsOfFinAddOrder (faltingsHodgeCls N X D) :=
  faltingsHodge_perp_square_zero_iff N X (T.chiTheta 0) (T.chiTheta_h05 h05 0)
    (T.chiTheta_isometry 0)
    (chiTheta_h07_onTheta N X hgX hA Γb p₀ hrep hAbel hpair T h05 h07 hKM hShift hBase 0) D hD hdeg

/-- **Theorem 4, last assertion** (p. 408) without `FaltingsThetaOnTheta`: `deg D = 0 ⇒ (D, D) ≤ 0`. -/
theorem faltingsHodge_index_nonpos_onTheta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hShift : FaltingsThetaOffThetaShifts X) (hBase : FaltingsThetaOffThetaBase N X T) :
    FaltingsHodgeIndexNonpos N X :=
  faltingsHodge_index_nonpos_closed N X (T.chiTheta 0) (T.chiTheta_h05 h05 0)
    (T.chiTheta_isometry 0)
    (chiTheta_h07_onTheta N X hgX hA Γb p₀ hrep hAbel hpair T h05 h07 hKM hShift hBase 0)

/-- **H11** without `FaltingsThetaOnTheta`: a numerically trivial divisor has torsion class. -/
theorem faltingsHodge_numTrivial_torsion_onTheta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hShift : FaltingsThetaOffThetaShifts X) (hBase : FaltingsThetaOffThetaBase N X T)
    (D : RR.Divisor X.C₀) (h : ∀ y, (faltingsModuliPairing N X).pair D y = 0) :
    IsOfFinAddOrder (faltingsHodgeCls N X D) :=
  faltingsHodge_numTrivial_torsion N X (T.chiTheta 0) (T.chiTheta_h05 h05 0)
    (T.chiTheta_isometry 0)
    (chiTheta_h07_onTheta N X hgX hA Γb p₀ hrep hAbel hpair T h05 h07 hKM hShift hBase 0) D h

/-- **Faltings 1984, Theorem 4(d)** (p. 408) without `FaltingsThetaOnTheta` (+ H12). -/
theorem faltingsHodge_theorem4d_onTheta (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g)
    (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hShift : FaltingsThetaOffThetaShifts X) (hBase : FaltingsThetaOffThetaBase N X T)
    (h12 : FaltingsHodgeMordellWeil N X) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∉ S, ∀ p q : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = v.asIdeal →
        (X.C₀.f q.1).asIdeal = v.asIdeal → p = q) ∧
      ((∃ h : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair h h) ∧
        ∀ x y : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair x x →
          (faltingsModuliPairing N X).pair x x * (faltingsModuliPairing N X).pair y y ≤
            (faltingsModuliPairing N X).pair x y ^ 2) ∧
      (∃ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S) → RR.Divisor X.C₀,
        FaltingsHodgeNegDef (faltingsModuliPairing N X) e) ∧
      ∀ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S + 1) →
          RR.Divisor X.C₀,
        ¬ FaltingsHodgeNegDef (faltingsModuliPairing N X) e :=
  faltingsHodge_theorem4d_closed N X hg hgen (T.chiTheta 0) (T.chiTheta_h05 h05 0)
    (T.chiTheta_isometry 0)
    (chiTheta_h07_onTheta N X hgX hA Γb p₀ hrep hAbel hpair T h05 h07 hKM hShift hBase 0) h12

end Moduli

end ArithCoh.Faltings.Theta4

#print axioms ArithCoh.Faltings.Theta4.nu_onTheta_insertion
#print axioms ArithCoh.Faltings.Theta4.quadCoeff_zero_of_frequently
#print axioms ArithCoh.Faltings.Theta4.chi_translate
#print axioms ArithCoh.Faltings.Theta4.pair_self_of_offThetaBase
#print axioms ArithCoh.Faltings.Theta4.chiTheta_h07_of_pairSelf
#print axioms ArithCoh.Faltings.Theta4.faltingsHodge_theorem4c_onTheta
#print axioms ArithCoh.Faltings.Theta4.chiTheta_h07_onTheta
#print axioms ArithCoh.Faltings.Theta4.faltingsHodge_perp_square_zero_iff_onTheta
#print axioms ArithCoh.Faltings.Theta4.faltingsHodge_index_nonpos_onTheta
#print axioms ArithCoh.Faltings.Theta4.faltingsHodge_numTrivial_torsion_onTheta
#print axioms ArithCoh.Faltings.Theta4.faltingsHodge_theorem4d_onTheta
