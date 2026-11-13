import FaltingsR08CovolumeChi
import FaltingsRRActualH0TorsionDirect

/-! # R05 with the actual H⁰ lattice: the corrected Corollary chain

`FaltingsR08LevelCore.covolume_eq` (rr/FaltingsR08.lean) and `FaltingsRRCorollaryLevel.covolume_eq`
(rr/FaltingsRRCorollary.lean) state the covolume of a *free* lattice in `Π_w ℂ^rk` for a *free*
measure `Π_w (data w).vol`, and `rk` is free too. The intended instance (`H⁰(X, O(nD))` in the
orthonormal coordinates of `Γ(X_w, O(nD))`) cannot be supplied when `K` has a real place and
`rk > 0`: `H⁰ ⊗ ℝ = (K ⊗ ℝ)^rk` has real dimension `rk [K:ℚ] < 2 rk #S_∞`, so `H⁰` is not a full
lattice there (`ArithCoh.Deligne.FRR.frrR08_not_isZLattice_euclidean_of_isReal`). So that
interface is unsuppliable (not provably false: its fields are free) for such `K`, and its
`covolume_eq` omits `#H⁰_tors`.

## The corrected chain (here)
Minkowski is applied in the actual space `E = originalHRMixedSpace C₀ O(nD) 0 = (K ⊗ ℝ)^rk` to the
actual lattice `frrR08ActualH0Lattice` (FRR's `originalHRMixedLattice`) with the actual Haar
measure `frrR08ActualH0Haar` (FRR's `originalHRZeroHaar`, density from the Green fold norm
`actualRRGreenLambdaNorm`), and `rk = originalHRRank (O(nD)) 0 = h⁰(X_K, O(nD))`.

* **`frrR08_actual_covolume_eq`** (proved; the corrected `covolume_eq`, no free field):
  if `H¹(X, O(nD))` is finite,
  `covol(H⁰, ν-Haar) = exp(−χ'(nD) − log #H¹(X, O(nD)) + rk · log covol O_K)`.
  From the adapter `frrR08_covolume_eq_exp_greenHaarChi` and `#H⁰_tors = 1`
  (`originalArithmeticH0_torsion_card_direct`).
* `FaltingsR08ActualLevel loss D n`: the remaining level-`n` input. Its fields are the Theorem-1
  volume data `data w` on `ℂ^rk` (rank fixed to the actual `rk`), a real-linear `frame : E → Π_w ℂ^rk`
  (coordinates of the place-`w` image of a section in the orthonormal basis `(data w).φ`),
  **`volume_ge`** — THE place where Theorem 1's metric enters (T1-N / X02):
  `Π_w V(L_w^n) ≤ e^{loss · rk} · ν-Haar(frame⁻¹(unit ball))`, plus `ae_ne_zero` and
  `section_divisor` (the dictionary `s ↦ s / 1_{nD}`, R06). For totally complex `K` with `frame`
  identifying `ν-Haar` with `Π_w (data w).vol` (Theorem 1's metric on `det Γ(X_w, O(nD))` equal to
  `actualRRGreenLambdaNorm`), `volume_ge` holds with `loss = 0` (`frrR08_volume_ge_of_map`). For a
  real place `frame` is the real-form inclusion and `loss` absorbs the real/complex ball comparison.
* **`faltingsRRCorollary_of_R08_actual`**: the Corollary from the generic-curve facts `hF`
  (R08 gives `#H¹ < ∞` for `n ≥ n₀`), `deg D_K > 0`, `(D, D) > 0`, `μ_w(X_w) = 1` and
  `FaltingsR08ActualCorollaryInput`; `covolume_eq` is no longer an input. Valid for every `K`
  (Minkowski exponent `2^{rk [K:ℚ]}`).
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Theorem2
open ArithCoh.Faltings.Zeta ArithCoh.Faltings.RRCorollary
open MeasureTheory Set Metric
open scoped Classical BigOperators TensorProduct

local macro "r08CorCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "r08CorDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.R08

section ActualCorollary
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance faltingsR08CorTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance faltingsR08CorMeasurableSpace (w : InfinitePlace K) :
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
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

/-- The actual lattice `H⁰(X, O(nD)) ⊂ (K ⊗ ℝ)^rk` (FRR's `originalHRMixedLattice … 0`). -/
abbrev frrR08ActualH0Lattice (D : RR.Divisor C₀) (n : ℕ) :
    Submodule ℤ (originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) :=
  (r08CorCoordinates% originalHRMixedLattice) C₀ (RR.divisorSheaf C₀ hregular hdim (n • D))
    (RR.divisorSheaf_locallyRankOne C₀ hregular hdim (n • D)) 0

/-- The actual Haar measure on `H⁰ ⊗ ℝ` (FRR's `originalHRZeroHaar` for the Green fold norm). -/
abbrev frrR08ActualH0Haar (D : RR.Divisor C₀) (n : ℕ) :
    Measure (originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) :=
  (r08CorDensity% originalHRZeroHaar) C₀ (RR.divisorSheaf C₀ hregular hdim (n • D))
    (RR.divisorSheaf_locallyRankOne C₀ hregular hdim (n • D))
    (frrR08GreenNorm C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI (n • D))

instance frrR08ActualH0Lattice_discrete (D : RR.Divisor C₀) (n : ℕ) :
    DiscreteTopology (frrR08ActualH0Lattice C hregular hdim D n) :=
  (r08CorDensity% originalHRMixedLattice_isDiscrete) C₀ _ _ 0

instance frrR08ActualH0Lattice_isZLattice (D : RR.Divisor C₀) (n : ℕ) :
    IsZLattice ℝ (frrR08ActualH0Lattice C hregular hdim D n) :=
  (r08CorDensity% originalHRMixedLattice_isZLattice) C₀ _ _ 0

instance frrR08ActualH0Haar_isAddHaar (D : RR.Divisor C₀) (n : ℕ) :
    (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n).IsAddHaarMeasure :=
  (r08CorDensity% originalHRZeroHaar_isAddHaar) C₀ _ _ _
    (fun w t ht => actualRRGreenLambdaNorm_pos C₀ hregular hdim hSmooth P A _ ν0 hν0Hom hν0Pos
      (n • D) w t ht)

/-- **The corrected `covolume_eq`** (X01 + `H⁰` torsion free), no free field: if `H¹(X, O(nD))` is
finite, `covol(H⁰(X, O(nD)), ν-Haar) = exp(−χ'(nD) − log #H¹ + h⁰(X_K, O(nD)) · log covol O_K)`. -/
theorem frrR08_actual_covolume_eq (D : RR.Divisor C₀) (n : ℕ)
    (hfin : Finite (frrR08H1 C₀ hregular hdim (n • D))) :
    ZLattice.covolume (frrR08ActualH0Lattice C hregular hdim D n)
        (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n) =
      Real.exp (-actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
            (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) ν0 hν0Hom
            hν0Pos (n • D) -
          Real.log (Nat.card (frrR08H1 C₀ hregular hdim (n • D))) +
          (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 : ℝ) *
            Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K)) := by
  have h := frrR08_covolume_eq_exp_greenHaarChi C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI
    D n hfin
  rw [originalArithmeticH0_torsion_card_direct C₀ (RR.divisorSheaf C₀ hregular hdim (n • D))
    (RR.divisorSheaf_locallyRankOne C₀ hregular hdim (n • D)), Nat.cast_one, one_mul] at h
  exact h

/-- The level-`n` input of the corrected Corollary chain. `rk`, the lattice and the Haar measure
are the actual ones; `volume_ge` is where Theorem 1's metric (T1-N / X02) enters. -/
structure FaltingsR08ActualLevel (loss : ℝ) (D : RR.Divisor C₀) (n : ℕ) where
  /-- Theorem-1 volume data on `Γ(X_w, O(nD)) ≅ ℂ^rk`, `rk = h⁰(X_K, O(nD))`. -/
  data : ∀ w : InfinitePlace K,
    FaltingsT2VolumeData (faltingsRRCorMeasure C hSmooth P A w)
      (faltingsRRCorGreen C hSmooth P A hGI w)
      (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)
  /-- `H⁰ ⊗ ℝ → Π_w Γ(X_w, O(nD))`, in the orthonormal coordinates of `data w`. -/
  frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 →ₗ[ℝ]
    (InfinitePlace K →
      EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)))
  /-- **T1-N / X02**: the actual Haar measure of the product of the `L²` unit balls is at least
  `e^{−loss·rk} Π_w V(L_w^n)` (equality, `loss = 0`, for totally complex `K` once Theorem 1's
  metric is `actualRRGreenLambdaNorm`; `frrR08_volume_ge_of_map`). -/
  volume_ge : ∏ w, ENNReal.ofReal (faltingsT2Volume (faltingsRRCorMeasure C hSmooth P A w)
      (faltingsRRCorGreen C hSmooth P A hGI w) (data w)) ≤
    ENNReal.ofReal (Real.exp (loss *
        (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 : ℝ))) *
      frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n
        (frame ⁻¹' closedBall 0 1)
  ae_ne_zero : ∀ (w : InfinitePlace K)
    (c : EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))),
    c ≠ 0 → ∀ᵐ x ∂(faltingsRRCorMeasure C hSmooth P A w), (∑ j, c j * (data w).φ j x) ≠ 0
  /-- R06 dictionary `s ↦ s / 1_{nD}` for the actual lattice points. -/
  section_divisor : ∀ x ∈ frrR08ActualH0Lattice C hregular hdim D n, x ≠ 0 →
    (∀ w : InfinitePlace K, (∫ y, Real.log ‖∑ j, frame x w j * (data w).φ j y‖
      ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 0) →
    ∃ f : C.X.functionFieldˣ, FaltingsArakelovPositive (n • D +
      RR.arakelovPrincipal C₀ hregular hSmooth P A f)

/-- **Totally complex case of `volume_ge`**: if `frame` pushes the actual Haar measure to the
product of the Theorem-1 volumes (T1-N: Theorem 1's metric is `actualRRGreenLambdaNorm`; frame
change by `frrR08MatrixMap_det`), then `volume_ge` holds with `loss = 0`. -/
theorem frrR08_volume_ge_of_map (D : RR.Divisor C₀) (n : ℕ)
    (data : ∀ w : InfinitePlace K,
      FaltingsT2VolumeData (faltingsRRCorMeasure C hSmooth P A w)
        (faltingsRRCorGreen C hSmooth P A hGI w)
        (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))
    (frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 →ₗ[ℝ]
      (InfinitePlace K →
        EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))))
    (hmap : Measure.map frame
        (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n) =
      Measure.pi fun w => (data w).vol) :
    ∏ w, ENNReal.ofReal (faltingsT2Volume (faltingsRRCorMeasure C hSmooth P A w)
        (faltingsRRCorGreen C hSmooth P A hGI w) (data w)) ≤
      ENNReal.ofReal (Real.exp ((0 : ℝ) *
          (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 : ℝ))) *
        frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n
          (frame ⁻¹' closedBall 0 1) := by
  rw [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    ← Measure.map_apply (LinearMap.continuous_of_finiteDimensional frame).measurable
      measurableSet_closedBall, hmap,
    faltingsRRCor_pi_closedBall (fun w => faltingsRRCorGreen_pos C hSmooth P A hGI w) data]

/-- The input of the corrected Corollary for all large `n`: ranks are the actual `h⁰(X_K, O(nD))`. -/
structure FaltingsR08ActualCorollaryInput (D : RR.Divisor C₀) where
  deg : ℕ
  deg_pos : 0 < deg
  start : ℕ
  loss : ℝ
  level : ∀ n : ℕ, start ≤ n →
    FaltingsR08ActualLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI loss D n
  rank_pos : ∀ n : ℕ, start ≤ n →
    0 < originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0
  rank_le : ∀ n : ℕ, start ≤ n →
    originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 ≤ n * deg
  vLower : ℝ
  vLower_pos : 0 < vLower
  v_ge : ∀ n (hn : start ≤ n) (w : InfinitePlace K) Q,
    (faltingsT2EvalMatrix ((level n hn).data w).φ Q).det ≠ 0 → vLower ≤ ((level n hn).data w).v Q

variable (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)

local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI
local notation "I'" => actualRRIntersection C₀ hregular hdim hSmooth P A hCon
local notation "χ'" => actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos

theorem frrR08_finrank_mixedSpacePi (r : ℕ) :
    finrank ℝ (Fin r → mixedEmbedding.mixedSpace K) = r * finrank ℚ K := by
  rw [Module.finrank_pi_fintype]
  simp only [mixedEmbedding.finrank, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

include omega_rel eOmega in
/-- **The Corollary to Theorem 3, corrected chain** (any number field `K`): given the generic-curve
facts (R08: `#H¹(X, O(nD)) < ∞` for `n ≫ 0`), `deg D_K > 0`, `(D, D) > 0`, `μ_w(X_w) = 1` and the
input `FaltingsR08ActualCorollaryInput` (no covolume field: the covolume of the actual `H⁰` lattice
is `frrR08_actual_covolume_eq`), `n D` is linearly equivalent to a positive Arakelov divisor for
`n ≫ 0`. -/
theorem faltingsRRCorollary_of_R08_actual (D : RR.Divisor C₀)
    (hF : FaltingsZetaGenericCurveFacts C₀ hregular hdim)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1)
    (hD : 0 < (I').pair D D)
    (In : FaltingsR08ActualCorollaryInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P A D := by
  obtain ⟨N, hNdef⟩ : ∃ N, N = Fintype.card (InfinitePlace K) := ⟨_, rfl⟩
  have hN : 0 < N := hNdef ▸ Fintype.card_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨dK, hdK⟩ : ∃ dK : ℕ, dK = finrank ℚ K := ⟨_, rfl⟩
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
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ =
      |actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon omega_rel eOmega D| / 2 +
        |χ' 0| := ⟨_, rfl⟩
  obtain ⟨lb, hlb_def⟩ : ∃ lb : ℝ, lb = |Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K)| :=
    ⟨_, rfl⟩
  have hlb : 0 ≤ lb := hlb_def ▸ abs_nonneg _
  obtain ⟨n₂, hn₂⟩ := faltingsRRCor_eventually_lt q B₁
    (dg * lb + dg * dK * Real.log 2 + dg * |In.loss|) hq
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = frrR08Start C₀ hregular hdim hF D hDdeg := ⟨_, rfl⟩
  refine ⟨max (max In.start n₀) (max n₂ (max D₀ 1)), fun n hn => ?_⟩
  have hns : In.start ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnD : D₀ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hfin : Finite (frrR08H1 C₀ hregular hdim (n • D)) :=
    (frrR08Start_spec C₀ hregular hdim hF D hDdeg n (hn₀ ▸ hn0)).2.2
  obtain ⟨L, hL⟩ : ∃ L, L = In.level n hns := ⟨_, rfl⟩
  have hLrk_pos : 0 < originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 :=
    In.rank_pos n hns
  have hLrk_le : originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 ≤ n * In.deg :=
    In.rank_le n hns
  have hLv : ∀ w Q, (faltingsT2EvalMatrix (L.data w).φ Q).det ≠ 0 → In.vLower ≤ (L.data w).v Q :=
    hL ▸ In.v_ge n hns
  haveI : ∀ w, (L.data w).vol.IsAddHaarMeasure := fun w =>
    (L.data w).vol_isAddHaar (faltingsRRCorGreen_pos C hSmooth P A hGI w)
  haveI : ∀ w, SigmaFinite (L.data w).vol := fun w => inferInstance
  -- R09 + R10: the Minkowski threshold, in the actual space `(K ⊗ ℝ)^rk`
  have hmink : ENNReal.ofReal (ZLattice.covolume (frrR08ActualH0Lattice C hregular hdim D n)
        (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n)) *
      2 ^ finrank ℝ (originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) <
      frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n
        (L.frame ⁻¹' closedBall 0 1) := by
    have hvol := L.volume_ge
    rw [frrR08_actual_covolume_eq C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n hfin,
      frrR08_finrank_mixedSpacePi, ← hdK]
    set rk : ℕ := originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 with hrk
    have hrk' : (rk : ℝ) ≤ n * dg := by
      rw [hdg]; exact_mod_cast hLrk_le
    have hrk0 : (0 : ℝ) ≤ rk := Nat.cast_nonneg _
    -- the volume side
    have hV : ∀ w, ENNReal.ofReal (Real.exp (-(ε * ((n * In.deg : ℕ) : ℝ) ^ 2))) ≤
        ENNReal.ofReal (faltingsT2Volume (faltingsRRCorMeasure C hSmooth P A w)
          (faltingsRRCorGreen C hSmooth P A hGI w) (L.data w)) := by
      intro w
      refine ENNReal.ofReal_le_ofReal ?_
      have hdw : d₀ w ≤ n * In.deg :=
        le_trans (hD₀ ▸ Finset.le_sup (f := d₀) (Finset.mem_univ w))
          (le_trans hnD (Nat.le_mul_of_pos_right n In.deg_pos))
      exact hd₀ w (n * In.deg) hdw rk hLrk_pos hLrk_le (L.data w) (hLv w)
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
    -- the covolume side
    have hh1 : 0 ≤ Real.log (Nat.card (frrR08H1 C₀ hregular hdim (n • D)) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')
    have hchi := faltingsRRCor_chi_lower C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel
      eOmega hGI D n
    have hlogb : (rk : ℝ) * Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K) ≤ n * dg * lb := by
      rw [hlb_def]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hrk0).trans
        (mul_le_mul_of_nonneg_right hrk' (abs_nonneg _))
    have hloss : In.loss * rk ≤ dg * |In.loss| * n := by
      calc In.loss * rk ≤ |In.loss| * rk := mul_le_mul_of_nonneg_right (le_abs_self _) hrk0
        _ ≤ |In.loss| * (n * dg) := mul_le_mul_of_nonneg_left hrk' (abs_nonneg _)
        _ = dg * |In.loss| * n := by ring
    have h2pow : ((2 : ℝ) ^ (rk * dK)) = Real.exp ((rk * dK : ℕ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    have h2le : ((rk * dK : ℕ) : ℝ) * Real.log 2 ≤ dg * dK * Real.log 2 * n := by
      push_cast
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have hdK0 : (0 : ℝ) ≤ dK := Nat.cast_nonneg _
      calc (rk : ℝ) * dK * Real.log 2 = (dK * Real.log 2) * rk := by ring
        _ ≤ (dK * Real.log 2) * (n * dg) := mul_le_mul_of_nonneg_left hrk' (by positivity)
        _ = dg * dK * Real.log 2 * n := by ring
    have hmain := hn₂ n hn2
    have hqn : (n : ℝ) ^ 2 * (I').pair D D / 2 = q * (n : ℝ) ^ 2 := by rw [hq_def]; ring
    rw [hqn, ← hB₁] at hchi
    -- combine: `covol · 2^d · e^{loss rk} < Π_w V_w ≤ e^{loss rk} · vol(body)`
    have he0 : ENNReal.ofReal (Real.exp (In.loss * rk)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    have hkey : ENNReal.ofReal (Real.exp (In.loss * rk)) *
        (ENNReal.ofReal (Real.exp (-χ' (n • D) -
          Real.log (Nat.card (frrR08H1 C₀ hregular hdim (n • D))) +
          (rk : ℝ) * Real.log (ArithCoh.Faltings.RR.actualRRBaseCovolume K))) * 2 ^ (rk * dK)) <
        ENNReal.ofReal (Real.exp (-(q / 2 * (n : ℝ) ^ 2))) := by
      rw [show (2 : ENNReal) ^ (rk * dK) = ENNReal.ofReal ((2 : ℝ) ^ (rk * dK)) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, h2pow, ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp]
      linarith
    exact (ENNReal.mul_right_strictMono he0 ENNReal.ofReal_ne_top).lt_iff_lt.mp
      (lt_of_lt_of_le hkey (le_trans hprod hvol))
  obtain ⟨x, hxΛ, hx0, hxs⟩ := faltingsRRCor_minkowski (frrR08ActualH0Lattice C hregular hdim D n)
    (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n)
    (L.frame ⁻¹' closedBall 0 1)
    (fun y hy => by simpa [Set.mem_preimage, map_neg] using hy)
    ((convex_closedBall 0 1).linear_preimage L.frame) hmink
  -- R06: the lattice point satisfies the log-norm inequalities
  refine L.section_divisor x hxΛ hx0 fun w => ?_
  haveI : IsProbabilityMeasure (faltingsRRCorMeasure C hSmooth P A w) := ⟨hμ1 w⟩
  have hxs' : L.frame x ∈ closedBall 0 1 := hxs
  have hxw : ‖L.frame x w‖ ≤ 1 := (norm_le_pi_norm (L.frame x) w).trans (by simpa using hxs')
  have hL2 : (∫ y, ‖∑ j, L.frame x w j * (L.data w).φ j y‖ ^ 2
      ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 1 := by
    rw [faltingsT2_l2_combination _ _ (L.data w).memLp (L.data w).orthonormal]
    have h := EuclideanSpace.norm_sq_eq (L.frame x w)
    have : ‖L.frame x w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (L.frame x w)]
    linarith
  by_cases hxw0 : L.frame x w = 0
  · simp [hxw0]
  · refine faltingsRRCor_logNorm_nonpos _ _ ?_ (L.ae_ne_zero w (L.frame x w) hxw0) hL2
    exact memLp_finset_sum _ fun j _ => ((L.data w).memLp j).const_mul (L.frame x w j)

end ActualCorollary
end ArithCoh.Faltings.R08

#print axioms ArithCoh.Faltings.R08.frrR08_actual_covolume_eq
#print axioms ArithCoh.Faltings.R08.frrR08_volume_ge_of_map
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_of_R08_actual
