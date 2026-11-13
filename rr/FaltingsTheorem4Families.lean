import FaltingsHodgeTheorem4Closed

/-! # Faltings 1984, Theorem 4(c), the last assertion of Theorem 4 and 4(d): H06 analysed

Faltings, *Calculus on arithmetic surfaces*, pp. 395–402 and 408–410. Roadmap rev 8, rows
"Thm 4(c)", "Thm 4, last assertion", "Thm 4(d)", whose only open input was **H06**
(`FaltingsHodgeThetaIsometry`, "Theorem 1 in families").

## What H06 asserts (p. 409)

On the finite-type part `P ⊆ Pic^{g−1}(X/B)` with universal bundle `ℒ`, Faltings uses the
isomorphism `λ(Rp_*ℒ) ≅ O(−Θ)` and the sentence "by Theorem 1 this is an isometry (up to a
constant) if `O(Θ)` carries the metric `‖θ‖`". Pulled back along the section `s_E` of `P` given by
`O(E)`, `deg E = g − 1`, this is H06: `χ(E) = c − [K:ℚ]·h_Θ(O(E))`. The "family" is the family of
line bundles `L ∈ Pic^{g−1}(X_w)` on each FIXED Riemann surface `X_w` (not a family of curves:
`X` is fixed in Theorem 4). H06 has three ingredients:

1. **archimedean, off `Θ`**: for `L = O(E_w)` with `h⁰ = h¹ = 0` the Theorem-1 norm of the section
   `1` of `λ(L) = ℂ` is `exp(−δ/8)·‖θ‖(L)⁻¹` (Faltings p. 401–402), so that `‖θ‖` descends to
   `Pic^{g−1}(X_w) ∖ Θ`. **Proved here per fibre** (`xSigma_theorem1_theta_offTheta`,
   `xSigma_thetaNorm_linEquiv_invariant`) from D03 (`xSigma_D03_invariant_riemann`), Theorem 1(ii)
   (`xSigmaT1iiGeneral_of_pairGenerated`) and the accepted citations `XSigmaJacobiRepresentationDiv`,
   `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated` (no new citation).
2. **finite places**: the divisor of the canonical section of `λ(Rp_*ℒ)^{−1}` on `P` is `Θ` plus
   fibral components which are constant on each multidegree component of `P` (Knudsen–Mumford
   determinant of cohomology; `(s_E · Θ)_v = length H¹ − length H⁰_tors` at `v`).
3. **archimedean, on `Θ`**: at `L ∈ Θ` (`h⁰(L) > 0`) the identification of the Theorem-1 metric
   with the `‖θ‖`-metric is not a pointwise computation; Faltings obtains it from his construction
   of the degree-`(g − 1)` metric through `O(−Θ)` (p. 396–397) and uniqueness, i.e. from the
   smooth (or merely continuous) dependence of the Theorem-1 metric on `L ∈ Pic^{g−1}(X_w)`
   (L. Moret-Bailly, *Métriques permises*, Astérisque 127 (1985), exp. II; also the Quillen-metric
   comparison of Bost and Gillet–Soulé).

**Is H06 true as stated?** Yes for the intended data (`thetaHeight` the height of the divisor of
the canonical section of `λ^{−1}` on a single multidegree component of `P`, with `‖θ‖·exp(δ/8)`):
`χ` at degree `g − 1` is independent of the infinite coefficients (the increment is
`ε_w t (deg E + 1 − g) = 0`, `actualRRGreenHaarChi_infinite_increment`) and invariant under
`div̂ f` (RR + `(div̂ f, ·) = 0`), consistent with `thetaHeight ∘ pt`. If `T.InP` allows several
multidegree components, or `thetaHeight` is the height of the CLOSURE of the generic theta divisor
`Θ_K`, the identity holds only up to a bounded error (finitely many fibral constants), so one
constant `c` is too strong. **Theorem 4 only needs the bounded form**: the n²-coefficient of
`χ(E + nD)` does not see `O(1)` (even `O(n)`) errors. We therefore replace H06 by the strictly
weaker, robustly true

* **`FaltingsThetaFamilyWeilHeight T`** (named classical citation): `∃ c B`, for all `E ∈ P` of
  degree `g − 1`, `|χ(E) − (c − [K:ℚ]·h_Θ(pt E))| ≤ B`, i.e. `−χ/[K:ℚ]` is a Weil height for `Θ`
  on `P(K)`. Sources: Faltings 1984 p. 409 (with p. 396–397, 401); Moret-Bailly, Astérisque 127
  (1985), exp. II; Knudsen–Mumford (1976) for the finite part. `faltingsThetaFamilyWeilHeight_of_isometry`:
  H06 implies it.

## Final theorems (hypotheses: the paper's, `T` + H05 + `FaltingsThetaFamilyWeilHeight` + H07, H12)

* **`faltingsHodge_theorem4c_families`** (4(c)), `faltingsHodge_perp_square_zero_iff_families`;
* **`faltingsHodge_index_nonpos_families`** (last assertion of Theorem 4);
* **`faltingsHodge_numTrivial_torsion_families`** (H11);
* **`faltingsHodge_theorem4d_families`** (4(d): one plus sign, exactly `faltingsHodgeMinusCount`
  minus signs, the finite set `S` produced).

Method: from the bounded form we build the theta datum `T.chiTheta c` (same `InP`, same
`neronTate`, theta height `(c − χ)/[K:ℚ]`), which satisfies H06 exactly, H05 (same `InP`) and H07
(the quadratic part is unchanged up to `B/[K:ℚ]`); the closed theorems apply to it, and their
conclusions mention only `neronTate`, which is `T`'s.

**What remains** for a citation-free H06: ingredients 2 and 3 above, and the link of ingredient 1
to `χ` (the per-place reading of `χ(E)` for `H⁰(X_K, O(E)) = H¹(X_K, O(E)) = 0` through
`actualRRGreenLambdaLine_degree` and the bridge `actualRRGreenLambdaNorm_gaga_scalar_base`, plus a
concrete `thetaHeight`); `T` remains free data pinned by the hypotheses.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge ArithCoh.Faltings.RRCorollary
open scoped Classical BigOperators

/-! ### Ingredient 1: Theorem 1 versus `‖θ‖` off `Θ`, on one fibre `X_σ` -/

namespace ArithCoh.Faltings.Noether

open ArithCoh.RelativeCanonical ArithCoh.Faltings.Theorem2

local instance faltingsTheorem4FamiliesTopology {K : Type} [Field K] [NumberField K]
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
  [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S₀" => complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P
local notation "dAr" => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "θN" p₀ => xSigmaThetaNormPic C.toProjectiveFlatRelativeCurve σ hSmooth P hConnected
  (xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀)
local notation "δAr" p₀ => FaltingsDeltaSpec.delta
  (faltingsDeltaSpecXSigma_riemann C σ hSmooth P hGI hg hConnected p₀)

/-- **H06, ingredient 1 (Faltings p. 401–402, all of `Pic^{g−1}(X_σ) ∖ Θ`).** For the normalized
Theorem-1 system `ν` at `G_{μ_Ar}` and EVERY divisor `E` with `L(E) = Ω(E) = 0` (i.e. `O(E)` of
degree `g − 1` off `Θ`), `E` is linearly equivalent (`E − div f = ΣP − Q`) to a general divisor, and
`ν(E) · ‖θ‖(ΣP − Q) = exp(−δ/8)`: the λ-norm of `1` is `exp(−δ/8)·‖θ‖⁻¹`. Named inputs: the accepted
classical citations Jacobi inversion, Abel, and generation by pair-shaped principal divisors. -/
theorem xSigma_theorem1_theta_offTheta (p₀ : ComplexRationalPoint C₀ σ)
    (hrep : XSigmaJacobiRepresentationDiv C σ hSmooth P hGI hg hConnected p₀)
    (hAbel : XSigmaAbelPrincipal C σ hSmooth P hg hConnected p₀)
    (hpair : XSigmaPrincipalPairGenerated C σ hSmooth P hGI hg hConnected p₀)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    (hnorm : FaltingsNormalized C σ hSmooth P ν) (E : ComplexFibreAnalyticDivisor C₀ σ)
    (hL : finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth E) = 0)
    (hΩ : finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth E) = 0) :
    ∃ (N : ComplexFibreAnalyticDivisor C₀ σ) (_ : XSigmaUnit C₀ σ hSmooth N)
      (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q : ComplexRationalPoint C₀ σ),
      FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
          (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q ∧
        E - N = ∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1 ∧
        ν E * (θN p₀) Pt Q = Real.exp (-(δAr p₀) / 8) := by
  obtain ⟨N, u, hu, Pt, Q, hgen, hE⟩ :=
    xSigmaJacobiRepresentation_of_div C σ hSmooth P hGI hg hConnected p₀ hrep E hL hΩ
  have hT := xSigmaT1iiGeneral_of_pairGenerated C σ hSmooth P hGI hg hConnected p₀ hAbel hpair
  have h1 := hT N u hu ν hν E hL hΩ
  refine ⟨N, u, Pt, Q, hgen, hE, ?_⟩
  rw [← h1, hE]
  exact xSigma_D03_invariant_riemann C σ hSmooth P hGI hg hConnected p₀ hν hnorm Pt Q hgen

/-- **`‖θ‖` is a function on `Pic^{g−1}(X_σ) ∖ Θ`** (consequence of Theorem 1): two general
divisors `ΣP − Q`, `ΣP' − Q'` linearly equivalent to the same `E` with `L(E) = Ω(E) = 0` have the
same `‖θ‖`. Same named inputs as `xSigma_theorem1_theta_offTheta` (Abel, pair generation). -/
theorem xSigma_thetaNorm_linEquiv_invariant (p₀ : ComplexRationalPoint C₀ σ)
    (hAbel : XSigmaAbelPrincipal C σ hSmooth P hg hConnected p₀)
    (hpair : XSigmaPrincipalPairGenerated C σ hSmooth P hGI hg hConnected p₀)
    (E : ComplexFibreAnalyticDivisor C₀ σ)
    (hL : finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth E) = 0)
    (hΩ : finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth E) = 0)
    {N N' : ComplexFibreAnalyticDivisor C₀ σ} (u : XSigmaUnit C₀ σ hSmooth N)
    (u' : XSigmaUnit C₀ σ hSmooth N')
    (Pt Pt' : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q Q' : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q)
    (hgen' : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt' Q')
    (hE : E - N = ∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1)
    (hE' : E - N' = ∑ j, Finsupp.single (Pt' j) 1 - Finsupp.single Q' 1) :
    (θN p₀) Pt Q = (θN p₀) Pt' Q' := by
  obtain ⟨ν, hν, hnorm⟩ := xSigma_exists_normalized_system C σ hSmooth P hGI hg hConnected
  have hT := xSigmaT1iiGeneral_of_pairGenerated C σ hSmooth P hGI hg hConnected p₀ hAbel hpair
  obtain ⟨a, ha, hn⟩ := xSigmaUnit_exists_greenNorm C₀ σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
    hConnected u
  obtain ⟨a', ha', hn'⟩ := xSigmaUnit_exists_greenNorm C₀ σ hSmooth P
    (arakelovMuAr C σ hSmooth hGI hg) hConnected u'
  have h1 := hT N (u.smul a ha) hn ν hν E hL hΩ
  have h1' := hT N' (u'.smul a' ha') hn' ν hν E hL hΩ
  have e1 := xSigma_D03_invariant_riemann C σ hSmooth P hGI hg hConnected p₀ hν hnorm Pt Q hgen
  have e1' := xSigma_D03_invariant_riemann C σ hSmooth P hGI hg hConnected p₀ hν hnorm Pt' Q' hgen'
  rw [← hE, h1] at e1
  rw [← hE', h1'] at e1'
  have hne : ν E ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e1
    exact (Real.exp_pos _).ne' e1.symm
  exact mul_left_cancel₀ hne (e1.trans e1'.symm)

end Fibre

end ArithCoh.Faltings.Noether

/-! ### The minimal family citation and the final theorems -/

namespace ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} {N : FaltingsModuliNormalization g}
  {K : Type} [Field K] [NumberField K] {X : FaltingsModuliSurface K}

/-- **H06 in its minimal form** (named classical citation): `−χ/[K:ℚ]` is a Weil height for the
theta divisor on `P(K)`, i.e. `χ(E) = c − [K:ℚ]·h_Θ(O(E)) + O(1)` for `O(E) ∈ P`, `deg E = g − 1`.
Faltings 1984 p. 409 (`λ(Rp_*ℒ) ≅ O(−Θ)` isometric up to a constant, from Theorem 1 and its
construction p. 396–397, 401); Moret-Bailly, *Métriques permises*, Astérisque 127 (1985), exp. II
(continuity of the Theorem-1 metric over `Pic^{g−1}(X_w)`); Knudsen–Mumford (1976) for the finite
part. Strictly weaker than `FaltingsHodgeThetaIsometry` (`faltingsThetaFamilyWeilHeight_of_isometry`). -/
def FaltingsThetaFamilyWeilHeight (T : FaltingsHodgeThetaData N X) : Prop :=
  ∃ c B : ℝ, ∀ E : RR.Divisor X.C₀, faltingsHodgeDeg X E = (g : ℝ) - 1 → T.InP E →
    |faltingsModuliChi N X E - (c - (Module.finrank ℚ K : ℝ) * T.thetaHeight (T.pt E))| ≤ B

/-- H06 (exact isometry) implies the bounded form. -/
theorem faltingsThetaFamilyWeilHeight_of_isometry (T : FaltingsHodgeThetaData N X)
    (h06 : FaltingsHodgeThetaIsometry T) : FaltingsThetaFamilyWeilHeight T := by
  obtain ⟨c, hc⟩ := h06
  exact ⟨c, 0, fun E hE hP => by rw [hc E hE hP, sub_self, abs_zero]⟩

/-- The theta datum with the theta height read off `χ` (same `InP`, same Néron–Tate height). -/
def FaltingsHodgeThetaData.chiTheta (T : FaltingsHodgeThetaData N X) (c : ℝ) :
    FaltingsHodgeThetaData N X where
  InP := T.InP
  Pt := RR.Divisor X.C₀
  pt := id
  thetaHeight E := (c - faltingsModuliChi N X E) / (Module.finrank ℚ K : ℝ)
  neronTate := T.neronTate

theorem FaltingsHodgeThetaData.chiTheta_isometry (T : FaltingsHodgeThetaData N X) (c : ℝ) :
    FaltingsHodgeThetaIsometry (T.chiTheta c) := by
  refine ⟨c, fun E _ _ => ?_⟩
  have h0 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  change _ = c - (Module.finrank ℚ K : ℝ) *
    ((c - faltingsModuliChi N X E) / (Module.finrank ℚ K : ℝ))
  field_simp
  ring

theorem FaltingsHodgeThetaData.chiTheta_h05 (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) (c : ℝ) : FaltingsHodgeH05 (T.chiTheta c) :=
  ⟨h05.exists_base, h05.section_mem⟩

/-- H07 transfers to `T.chiTheta c` under H05 and the bounded form with constant `c`. -/
theorem FaltingsHodgeThetaData.chiTheta_h07 (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T) (c B : ℝ)
    (hW : ∀ E : RR.Divisor X.C₀, faltingsHodgeDeg X E = (g : ℝ) - 1 → T.InP E →
      |faltingsModuliChi N X E - (c - (Module.finrank ℚ K : ℝ) * T.thetaHeight (T.pt E))| ≤ B) :
    FaltingsHodgeNeronTate (T.chiTheta c) := by
  refine ⟨fun E D hE hEP hD hdeg => ?_, h07.nonneg, h07.eq_zero_iff, h07.posDef⟩
  obtain ⟨B₁, hB₁⟩ := h07.quadratic_part E D hE hEP hD hdeg
  set dK : ℝ := (Module.finrank ℚ K : ℝ) with hdK
  have hdK0 : 0 < dK := by rw [hdK]; exact_mod_cast Module.finrank_pos
  refine ⟨B₁ + |B| / dK, fun n => ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdegn : faltingsHodgeDeg X (E + n • D) = (g : ℝ) - 1 := by
    rw [faltingsHodgeDeg_add, faltingsHodgeDeg_nsmul, hdeg, mul_zero, add_zero, hE]
  have hW' := hW (E + n • D) hdegn (h05.section_mem E D hE hEP hD hdeg n)
  have h1 := hB₁ n
  set x := faltingsModuliChi N X (E + n • D)
  set h := T.thetaHeight (T.pt (E + n • D))
  set q := (n : ℝ) ^ 2 * T.neronTate (faltingsHodgeCls N X D)
  change |(c - x) / dK - q| ≤ (B₁ + |B| / dK) * ((n : ℝ) + 1)
  have he : (c - x) / dK - q = (h - q) - (x - (c - dK * h)) / dK := by
    field_simp
    ring
  have hB0 : |(x - (c - dK * h)) / dK| ≤ |B| / dK := by
    rw [abs_div, abs_of_pos hdK0]
    exact div_le_div_of_nonneg_right (hW'.trans (le_abs_self B)) hdK0.le
  have hB1 : 0 ≤ |B| / dK := div_nonneg (abs_nonneg B) hdK0.le
  rw [he]
  calc |(h - q) - (x - (c - dK * h)) / dK|
      ≤ |h - q| + |(x - (c - dK * h)) / dK| := abs_sub _ _
    _ ≤ B₁ * ((n : ℝ) + 1) + |B| / dK := add_le_add h1 hB0
    _ ≤ (B₁ + |B| / dK) * ((n : ℝ) + 1) := by nlinarith

variable (N X)

/-- **Faltings 1984, Theorem 4(c)** (p. 408–409): for `D ⟂ V_v` (all `v`) with `deg D = 0`,
`(D, D) = −2[K:ℚ]·ĥ(O(D))`. Inputs: the theta datum `T` with H05 (Picard section), the family
citation `FaltingsThetaFamilyWeilHeight` (H06, bounded form) and H07 (Néron–Tate). -/
theorem faltingsHodge_theorem4c_families (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) (hW : FaltingsThetaFamilyWeilHeight T)
    (h07 : FaltingsHodgeNeronTate T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D =
      -2 * (Module.finrank ℚ K : ℝ) * T.neronTate (faltingsHodgeCls N X D) := by
  obtain ⟨c, B, hcB⟩ := hW
  exact faltingsHodge_theorem4c N X (T.chiTheta c) (T.chiTheta_h05 h05 c) (T.chiTheta_isometry c)
    (T.chiTheta_h07 h05 h07 c B hcB) D hD hdeg

/-- Theorem 4(c), radical: for `D ⟂ V`, `(D, D) = 0` iff `O(D)` is torsion in `Jac(X_K)(K)`. -/
theorem faltingsHodge_perp_square_zero_iff_families (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) (hW : FaltingsThetaFamilyWeilHeight T)
    (h07 : FaltingsHodgeNeronTate T)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D = 0 ↔ IsOfFinAddOrder (faltingsHodgeCls N X D) := by
  obtain ⟨c, B, hcB⟩ := hW
  exact faltingsHodge_perp_square_zero_iff N X (T.chiTheta c) (T.chiTheta_h05 h05 c)
    (T.chiTheta_isometry c) (T.chiTheta_h07 h05 h07 c B hcB) D hD hdeg

/-- **Theorem 4, last assertion** (p. 408): `( , )` is negative semi-definite on the divisors
perpendicular to a fibre (`deg D = 0 ⇒ (D, D) ≤ 0`); actual fibres and vertical split proved. -/
theorem faltingsHodge_index_nonpos_families (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) (hW : FaltingsThetaFamilyWeilHeight T)
    (h07 : FaltingsHodgeNeronTate T) :
    FaltingsHodgeIndexNonpos N X := by
  obtain ⟨c, B, hcB⟩ := hW
  exact faltingsHodge_index_nonpos_closed N X (T.chiTheta c) (T.chiTheta_h05 h05 c)
    (T.chiTheta_isometry c) (T.chiTheta_h07 h05 h07 c B hcB)

/-- **H11** (p. 409–410): a numerically trivial divisor has torsion class in `Jac(X_K)(K)`. -/
theorem faltingsHodge_numTrivial_torsion_families (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) (hW : FaltingsThetaFamilyWeilHeight T)
    (h07 : FaltingsHodgeNeronTate T) (D : RR.Divisor X.C₀)
    (h : ∀ y, (faltingsModuliPairing N X).pair D y = 0) :
    IsOfFinAddOrder (faltingsHodgeCls N X D) := by
  obtain ⟨c, B, hcB⟩ := hW
  exact faltingsHodge_numTrivial_torsion N X (T.chiTheta c) (T.chiTheta_h05 h05 c)
    (T.chiTheta_isometry c) (T.chiTheta_h07 h05 h07 c B hcB) D h

/-- **Faltings 1984, Theorem 4(d)** (p. 408): for `g ≥ 2` the intersection form has one plus sign
and exactly `faltingsHodgeMinusCount` minus signs, for the finite set `S` of places with reducible
fibre (produced). Inputs: `T`, H05, `FaltingsThetaFamilyWeilHeight`, H07, H12 (Mordell–Weil). -/
theorem faltingsHodge_theorem4d_families (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g)
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (hW : FaltingsThetaFamilyWeilHeight T) (h07 : FaltingsHodgeNeronTate T)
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
        ¬ FaltingsHodgeNegDef (faltingsModuliPairing N X) e := by
  obtain ⟨c, B, hcB⟩ := hW
  exact faltingsHodge_theorem4d_closed N X hg hgen (T.chiTheta c) (T.chiTheta_h05 h05 c)
    (T.chiTheta_isometry c) (T.chiTheta_h07 h05 h07 c B hcB) h12

end ArithCoh.Faltings.HodgeIndex

#print axioms ArithCoh.Faltings.Noether.xSigma_theorem1_theta_offTheta
#print axioms ArithCoh.Faltings.Noether.xSigma_thetaNorm_linEquiv_invariant
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsThetaFamilyWeilHeight_of_isometry
#print axioms ArithCoh.Faltings.HodgeIndex.FaltingsHodgeThetaData.chiTheta_h07
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsHodge_theorem4c_families
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsHodge_perp_square_zero_iff_families
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsHodge_index_nonpos_families
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsHodge_numTrivial_torsion_families
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsHodge_theorem4d_families
