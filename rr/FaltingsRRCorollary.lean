import FaltingsTheorem2
import FaltingsRRCorollaryJensen
import FaltingsRRCorollaryChi
import FaltingsRRCorollaryMinkowski
import FaltingsArakelovPrincipal
import FaltingsRRHaarChi

/-! # R05: the Corollary to Theorem 3 (M17)

Faltings, *Calculus on arithmetic surfaces*, pp. 406–407:

> **Corollary.** Suppose `L` is an admissible hermitian line bundle on `X`, with `(L, L)` and
> `deg(L)` positive. Then there exists a number `n₀` such that for `n ≥ n₀`, `L^{⊗n}` is
> isomorphic to `O(D)` for a positive Arakelov divisor `D`.

We work with `L = O(D)` for an Arakelov divisor `D` (every admissible `L` is of this form,
`frrCanonical_everyLineIsDivisorial`, T3-D). "`L^n ≅ O(E)` with `E` positive" is
`n D + div̂ f` positive for some `f ∈ K(X)ˣ` (`FaltingsRRCorollaryConclusion`); this is the form
that Theorem 5(a) (C06) consumes.

## The proof (p. 407), as formalized
1. (R06, `faltingsRRCor_logNorm_nonpos`) By Jensen it suffices to find `0 ≠ f ∈ Γ(X, L^n)` with
   `∫ ‖f‖²_v dμ_v ≤ 1` at every infinite place.
2. (R07, `faltingsRRCor_minkowski`) Minkowski in `Γ(X, L^n) ⊗ ℝ = Π_v Γ(X_v, L_v^n)` for the
   product of the `L²` unit balls.
3. (R09, `faltingsRRCor_chi_lower` + `covolume_eq`) the covolume is
   `exp(−χ(L^n) − log #H¹(X, L^n) + rk · log covol O_K) ≤ exp(−n²(L, L)/2 + O(n))`, by Theorem 3.
4. (R10, `faltingsTheorem2` + `faltingsRRCor_pi_closedBall`) the product of the unit balls has
   volume `Π_v V(L_v^n) ≥ exp(−ε n²)` for any `ε > 0` and `n ≫ 0`.
5. `2^{dim} = exp(O(n))`; comparing exponents (`faltingsRRCor_eventually_lt`) gives the lattice
   point for `n ≫ 0`.

## Remaining hypotheses (the fields of `FaltingsRRCorollaryLevel` / `FaltingsRRCorollaryInput`)
Each field is either classical or the output of a roadmap row of another lane; none is a claim of
the Corollary itself.
* `data w : FaltingsT2VolumeData` — an `L²(μ_w)`-orthonormal basis of `Γ(X_w, L_w^n)` and the
  Theorem-1 volume on it, with Theorem 1's identity (★) (T1-iii, T1-Θ; see `FaltingsTheorem2Volume`);
  `vLower`, `v_ge`: the uniform lower bound of `v` (T1-Θ, D02: "comes from a metric on `O(−Θ)`").
* `lattice`, `discrete`, `isZLattice` — `H⁰(X, L^n)` as a full lattice in `Π_v Γ(X_v, L_v^n)`
  (coordinates of the orthonormal bases); `rk` its `O_K`-rank, which equals `h⁰(X_K, L_K^n)`
  (the same at every place).
* `h1Card`, `covolume_eq` — the arithmetic Euler characteristic. By X01
  (`actualRRCovolume_eq_exp_chi`, built) `covol = #tors · exp(−χ(H⁰) + rk · log covol O_K)`; `H⁰`
  is torsion free; Faltings' `χ(L^n) = χ(H⁰) − χ(H¹)` with the Theorem-1 volume (X02, T1-N) is
  identified with the built `χ' = actualRRGreenHaarChi` (X02); and `H¹(X, L^n)` is finite of
  order `h1Card` once `n deg L > 2g − 2` (R08: Serre vanishing of `H¹(X_K, L_K^n)`, classical).
* `ae_ne_zero` — a nonzero holomorphic section vanishes on a finite, hence `μ_v`-null, set
  (identity theorem; `μ_v` has a smooth density).
* `section_divisor` — the dictionary `Γ(X, O(nD)) ∋ s ↦ f = s / 1_{nD} ∈ K(X)`: `s` regular gives
  `ord(f) + n D_fin ≥ 0`, and `∫ log ‖s‖_v dμ_v ≤ 0` gives `n d_v + c_v(f) ≥ 0` for the
  Green-normalized metric on `O(nD)` and the probability measure `μ_v`.
* `deg`, `deg_pos`, `rank_pos`, `rank_le` — `deg L_K > 0` and `rk = n deg + 1 − g ≤ n deg`
  (Riemann–Roch on `X_K`, classical; `g ≥ 1`).
* The places are modelled as complex places (`Γ(X_v, L_v)` complex); for a real place
  `Γ(X, L) ⊗ K_v` is a real form and this input cannot be supplied, so the theorem is effectively
  for totally complex `K` (the case printed by Faltings, who writes
  `Γ(X, L) ⊗ ℝ = ⊕_{v ∈ S_∞} Γ(X_v, L_v)`).
* `hμ1`: `μ_v(X_v) = 1` (true for `μ_Ar`).

Proved here: **`faltingsRRCorollary`**.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Theorem2
open MeasureTheory Set Metric
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.RRCorollary

/-- A **positive** Arakelov divisor: all finite coefficients and all fibre coefficients are
`≥ 0`. -/
def FaltingsArakelovPositive {K : Type} [Field K] [NumberField K] {C : ProjectiveFlatRelativeCurve K}
    (E : RR.Divisor C) : Prop :=
  (∀ p, 0 ≤ E.1 p) ∧ ∀ w, 0 ≤ E.2 w

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance faltingsRRCorTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance faltingsRRCorMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding
      (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

/-- `μ_v`, the area measure at the infinite place `v`. -/
def faltingsRRCorMeasure (w : InfinitePlace K) : Measure (ComplexRationalPoint C₀ w.embedding) :=
  complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
    (P w) (A w)

instance faltingsRRCorMeasure_isFinite (w : InfinitePlace K) :
    IsFiniteMeasure (faltingsRRCorMeasure C hSmooth P A w) :=
  complexFibreGlobalAreaMeasure_isFiniteMeasure C₀ w.embedding hSmooth _ (P w) (A w)

/-- `G_v`, the Arakelov–Green function at `v`. -/
def faltingsRRCorGreen (w : InfinitePlace K) :
    ComplexRationalPoint C₀ w.embedding → ComplexRationalPoint C₀ w.embedding → ℝ :=
  complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)

theorem faltingsRRCorGreen_pos (w : InfinitePlace K) (x y : ComplexRationalPoint C₀ w.embedding)
    (hxy : x ≠ y) : 0 < faltingsRRCorGreen C hSmooth P A hGI w x y :=
  complexFibreMultiplicativeGreen_pos C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) x y hxy.symm

local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI
local notation "I'" => actualRRIntersection C₀ hregular hdim hSmooth P A hCon
local notation "χ'" => actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos

/-- The conclusion of the Corollary for an Arakelov divisor `D`: for `n ≫ 0`, `nD` is linearly
equivalent to a positive Arakelov divisor. -/
def FaltingsRRCorollaryConclusion (D : RR.Divisor C.toProjectiveFlatRelativeCurve) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ f : C.X.functionFieldˣ,
    FaltingsArakelovPositive (n • D + RR.arakelovPrincipal C.toProjectiveFlatRelativeCurve hregular
      hSmooth P A f)

/-- The input at level `n`: `H⁰(X, O(nD))` as a lattice in `Π_v Γ(X_v, O(nD)_v)` with the
Theorem-1 volumes. See the module docstring for the source of each field. -/
structure FaltingsRRCorollaryLevel (D : RR.Divisor C.toProjectiveFlatRelativeCurve) (n : ℕ) where
  rk : ℕ
  data : ∀ w : InfinitePlace K,
    FaltingsT2VolumeData (faltingsRRCorMeasure C hSmooth P A w)
      (faltingsRRCorGreen C hSmooth P A hGI w) rk
  lattice : Submodule ℤ (InfinitePlace K → EuclideanSpace ℂ (Fin rk))
  discrete : DiscreteTopology lattice
  isZLattice : IsZLattice ℝ lattice
  h1Card : ℕ
  h1Card_pos : 0 < h1Card
  covolume_eq : ZLattice.covolume lattice (Measure.pi fun w => (data w).vol) =
    Real.exp (-actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
          hSmooth hGI) ν0 hν0Hom hν0Pos (n • D) -
      Real.log h1Card + rk * Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K))
  ae_ne_zero : ∀ (w : InfinitePlace K) (c : EuclideanSpace ℂ (Fin rk)), c ≠ 0 →
    ∀ᵐ x ∂(faltingsRRCorMeasure C hSmooth P A w), (∑ j, c j * (data w).φ j x) ≠ 0
  section_divisor : ∀ x ∈ lattice, x ≠ 0 →
    (∀ w : InfinitePlace K, (∫ y, Real.log ‖∑ j, x w j * (data w).φ j y‖
      ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 0) →
    ∃ f : C.X.functionFieldˣ, FaltingsArakelovPositive (n • D +
      RR.arakelovPrincipal C.toProjectiveFlatRelativeCurve hregular hSmooth P A f)

/-- The input for all large `n`, with the uniform constants of Theorem 2. -/
structure FaltingsRRCorollaryInput (D : RR.Divisor C.toProjectiveFlatRelativeCurve) where
  deg : ℕ
  deg_pos : 0 < deg
  start : ℕ
  level : ∀ n : ℕ, start ≤ n →
    FaltingsRRCorollaryLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n
  rank_pos : ∀ n (hn : start ≤ n), 0 < (level n hn).rk
  rank_le : ∀ n (hn : start ≤ n), (level n hn).rk ≤ n * deg
  vLower : ℝ
  vLower_pos : 0 < vLower
  v_ge : ∀ n (hn : start ≤ n) (w : InfinitePlace K) Q,
    (faltingsT2EvalMatrix ((level n hn).data w).φ Q).det ≠ 0 → vLower ≤ ((level n hn).data w).v Q

theorem faltingsRRCor_finrank (r : ℕ) :
    finrank ℝ (InfinitePlace K → EuclideanSpace ℂ (Fin r)) =
      Fintype.card (InfinitePlace K) * (2 * r) := by
  rw [Module.finrank_pi_fintype]
  simp only [faltingsT2_finrank_real, Finset.sum_const, Finset.card_univ, smul_eq_mul]

include omega_rel eOmega in
/-- **R05, the Corollary to Theorem 3** (Faltings pp. 406–407): if `(D, D) > 0` (and
`deg D_K > 0`, through the input), then for `n ≫ 0` the divisor `n D` is linearly equivalent to
a positive Arakelov divisor. -/
theorem faltingsRRCorollary (D : RR.Divisor C.toProjectiveFlatRelativeCurve)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1)
    (hD : 0 < (I').pair D D)
    (In : FaltingsRRCorollaryInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P A D := by
  obtain ⟨N, hNdef⟩ : ∃ N, N = Fintype.card (InfinitePlace K) := ⟨_, rfl⟩
  have hN : 0 < N := hNdef ▸ Fintype.card_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨q, hq_def⟩ : ∃ q, q = (I').pair D D / 2 := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hq_def]; positivity
  obtain ⟨dg, hdg⟩ : ∃ dg : ℝ, dg = (In.deg : ℝ) := ⟨_, rfl⟩
  have hdg1 : (1 : ℝ) ≤ dg := by rw [hdg]; exact_mod_cast In.deg_pos
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = q / (2 * N * dg ^ 2) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hT2 := fun w : InfinitePlace K => faltingsTheorem2 C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) ε hε In.vLower In.vLower_pos
  choose d₀ hd₀ using hT2
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = Finset.univ.sup d₀ := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = |actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon
      omega_rel eOmega D| / 2 + |χ' 0| := ⟨_, rfl⟩
  obtain ⟨lb, hlb_def⟩ : ∃ lb : ℝ, lb = |Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K)| :=
    ⟨_, rfl⟩
  have hlb : 0 ≤ lb := hlb_def ▸ abs_nonneg _
  obtain ⟨n₂, hn₂⟩ := faltingsRRCor_eventually_lt q B₁ (dg * lb + 2 * N * dg * Real.log 2) hq
  refine ⟨max In.start (max n₂ (max D₀ 1)), fun n hn => ?_⟩
  have hns : In.start ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnD : D₀ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn1 : 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  obtain ⟨L, hL⟩ : ∃ L, L = In.level n hns := ⟨_, rfl⟩
  have hLrk_pos : 0 < L.rk := hL ▸ In.rank_pos n hns
  have hLrk_le : L.rk ≤ n * In.deg := hL ▸ In.rank_le n hns
  have hLv : ∀ w Q, (faltingsT2EvalMatrix (L.data w).φ Q).det ≠ 0 → In.vLower ≤ (L.data w).v Q :=
    hL ▸ In.v_ge n hns
  haveI := L.discrete
  haveI := L.isZLattice
  haveI : ∀ w, (L.data w).vol.IsAddHaarMeasure := fun w =>
    (L.data w).vol_isAddHaar (faltingsRRCorGreen_pos C hSmooth P A hGI w)
  haveI : ∀ w, SigmaFinite (L.data w).vol := fun w => inferInstance
  -- R09 + R10: the Minkowski threshold
  have hmink : ENNReal.ofReal (ZLattice.covolume L.lattice (Measure.pi fun w => (L.data w).vol)) *
      2 ^ finrank ℝ (InfinitePlace K → EuclideanSpace ℂ (Fin L.rk)) <
      (Measure.pi fun w => (L.data w).vol) (closedBall 0 1) := by
    have hpi := faltingsRRCor_pi_closedBall (fun w => faltingsRRCorGreen_pos C hSmooth P A hGI w)
      L.data
    rw [hpi, L.covolume_eq, faltingsRRCor_finrank, ← hNdef]
    have hrk : (L.rk : ℝ) ≤ n * dg := by
      rw [hdg]; exact_mod_cast hLrk_le
    have hrk0 : (0 : ℝ) ≤ L.rk := Nat.cast_nonneg _
    -- the volume side
    have hV : ∀ w, ENNReal.ofReal (Real.exp (-(ε * ((n * In.deg : ℕ) : ℝ) ^ 2))) ≤ ENNReal.ofReal (faltingsT2Volume
        (faltingsRRCorMeasure C hSmooth P A w) (faltingsRRCorGreen C hSmooth P A hGI w) (L.data w)) := by
      intro w
      refine ENNReal.ofReal_le_ofReal ?_
      have hdw : d₀ w ≤ n * In.deg :=
        le_trans (hD₀ ▸ Finset.le_sup (f := d₀) (Finset.mem_univ w)) (le_trans hnD (Nat.le_mul_of_pos_right n In.deg_pos))
      exact hd₀ w (n * In.deg) hdw L.rk hLrk_pos hLrk_le (L.data w) (hLv w)
    have hprod : ENNReal.ofReal (Real.exp (-(q / 2 * (n : ℝ) ^ 2))) ≤
        ∏ w, ENNReal.ofReal (faltingsT2Volume (faltingsRRCorMeasure C hSmooth P A w)
          (faltingsRRCorGreen C hSmooth P A hGI w) (L.data w)) := by
      refine le_trans (le_of_eq ?_) (Finset.prod_le_prod' fun w _ => hV w)
      rw [Finset.prod_const, Finset.card_univ, ← hNdef, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      congr 2
      push_cast
      rw [hε_def, hdg]
      have hd0 : (In.deg : ℝ) ≠ 0 := by exact_mod_cast In.deg_pos.ne'
      field_simp
    refine lt_of_lt_of_le ?_ hprod
    -- the covolume side
    have hh1 : 0 ≤ Real.log (L.h1Card : ℝ) := Real.log_nonneg (by exact_mod_cast L.h1Card_pos)
    have hchi := faltingsRRCor_chi_lower C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel
      eOmega hGI D n
    have hlogb : (L.rk : ℝ) * Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K) ≤ n * dg * lb := by
      rw [hlb_def]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hrk0).trans
        (mul_le_mul_of_nonneg_right hrk (abs_nonneg _))
    have h2pow : ((2 : ℝ) ^ (N * (2 * L.rk))) = Real.exp ((N * (2 * L.rk) : ℕ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    have h2le : ((N * (2 * L.rk) : ℕ) : ℝ) * Real.log 2 ≤ 2 * N * dg * Real.log 2 * n := by
      push_cast
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have h' : (N : ℝ) * L.rk ≤ N * (n * dg) := mul_le_mul_of_nonneg_left hrk hNR.le
      calc (N : ℝ) * (2 * L.rk) * Real.log 2 = 2 * Real.log 2 * (N * L.rk) := by ring
        _ ≤ 2 * Real.log 2 * (N * (n * dg)) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = 2 * N * dg * Real.log 2 * n := by ring
    rw [show (2 : ENNReal) ^ (N * (2 * L.rk)) = ENNReal.ofReal ((2 : ℝ) ^ (N * (2 * L.rk))) by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, h2pow, ← Real.exp_add]
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp]
    have hmain := hn₂ n hn2
    have hqn : (n : ℝ) ^ 2 * (I').pair D D / 2 = q * (n : ℝ) ^ 2 := by rw [hq_def]; ring
    rw [hqn, ← hB₁] at hchi
    nlinarith
  obtain ⟨x, hxΛ, hx0, hxs⟩ := faltingsRRCor_minkowski L.lattice
    (Measure.pi fun w => (L.data w).vol) (closedBall 0 1)
    (fun y hy => by simpa using hy) (convex_closedBall 0 1) hmink
  -- R06: the lattice point satisfies the log-norm inequalities
  refine L.section_divisor x hxΛ hx0 fun w => ?_
  haveI : IsProbabilityMeasure (faltingsRRCorMeasure C hSmooth P A w) := ⟨hμ1 w⟩
  have hxw : ‖x w‖ ≤ 1 := (norm_le_pi_norm x w).trans (by simpa using hxs)
  have hL2 : (∫ y, ‖∑ j, x w j * (L.data w).φ j y‖ ^ 2
      ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 1 := by
    rw [faltingsT2_l2_combination _ _ (L.data w).memLp (L.data w).orthonormal]
    have h := EuclideanSpace.norm_sq_eq (x w)
    have : ‖x w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x w)]
    linarith
  by_cases hxw0 : x w = 0
  · simp [hxw0]
  · refine faltingsRRCor_logNorm_nonpos _ _ ?_ (L.ae_ne_zero w (x w) hxw0) hL2
    exact memLp_finset_sum _ fun j _ => ((L.data w).memLp j).const_mul (x w j)

end ArithCoh.Faltings.RRCorollary
