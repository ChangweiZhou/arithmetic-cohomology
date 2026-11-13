module

public import FaltingsZetaFixedClassSubvariety
public import RequestProject.Faltings.Calculus.DivisorZetaLatticeThetaTail
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! # M21c, Z07 closing: lattice-point count with error, and the orbit count

Faltings 1984, §8, p.421. `FaltingsZetaUnitOrbitCount` (rr/FaltingsZetaFixedClassLattice.lean)
asks for `#{unit orbits q | exp λ(q) ≤ T} = c·T^n + O(T^{n−δ})`. Mathlib v4.28 has only the
limit form of lattice-point counting (`ZLattice.covolume.tendsto_card_le_div`,
`tendsto_card_div_pow`), with no error term. This file proves the error term and reduces the
orbit count to one geometric statement.

## 1. The lattice count with error (proved)

Let `b` be an `ℝ`-basis of `E`, `L = span_ℤ b`, `F` its fundamental parallelepiped
(`ZSpan.fundamentalDomain`, so `μ F` is the covolume), and `D = Σ‖bᵢ‖ + 1`. The
**boundary layer** of `A` at scale `ε` is
`faltingsZetaBoundaryLayer A ε = {y | ∃ a ∈ A, dist y a ≤ ε} ∩ {y | ∃ b ∉ A, dist y b ≤ ε}`.

* `faltingsZeta_card_sub_volume_le`: for bounded measurable `A`,
  `|#(L ∩ A)·μ(F) − μ(A)| ≤ μ(layer(A, 2D))`. (Disjoint translates `x + F`, `x ∈ L`, tile `E`;
  translates meeting `A` but not based in `A`, or based in `A` but leaving it, lie in the layer.)
* `faltingsZeta_lattice_count_error`: if `μ(layer(S, ε)) ≤ K·(ε + ε^N)` for all `ε > 0`
  (`N = dim E`), then `|#(L ∩ R•S)·μ(F) − μ(S)·R^N| ≤ C·R^{N−1}` for all `R ≥ 1`.
  The layer bound is the standard "(N−1)-dimensional Minkowski content" input. A bounded set
  whose boundary is covered by finitely many Lipschitz images of `[0,1]^{N−1}` satisfies it
  (Davenport's condition).

## 2. The orbit count from a fundamental region (reduction)

`FaltingsZetaUnitFundamentalRegion μ b wq S d w` is the exact geometric input. `S ⊆ E` is
bounded and measurable with `μ S > 0`, and its boundary layer has volume `O(ε + ε^N)`. For
`T ≥ 1` the count satisfies `w·#{q | wq q ≤ T} = #(L ∩ T^{1/d}•S)`, where `w = #(torsion units)`.
For the fixed-class series, `E = Π_{v∈S∞} Γ ⊗ K_v`, `L` is the image of the integral `H⁰`,
`d = [K:ℚ]`, and `S = {f in a fundamental cone for the units | λ(f) ≤ 0}`. The cone is Dirichlet's
fundamental domain for the log-unit lattice inside the hyperplane `Σ ε_v x_v = 0`, as in Mathlib's
`NumberField.mixedEmbedding.fundamentalCone` for `n = 1`. The count identity uses the homogeneity
`λ(t·f) = d·log t + λ(f)`.

* `FaltingsZetaUnitFundamentalRegion.powerSavingCount`: the region gives
  `FaltingsZetaPowerSavingCount wq (μ S/(w·μ F)) n (n − 1/d)` when `dim E = n·d`.
* `faltingsZetaUnitOrbitCount_of_fundamentalRegion`: hence `FaltingsZetaUnitOrbitCount` with
  `δ = 1/[K:ℚ]`, and therefore Z07's continuation and pole
  (`faltingsZeta_fixedClass_meromorphic_of_fundamentalRegion`).

## 3. Hypotheses of Z08 discharged

* `faltingsZeta_sep_of_discrete`: the separation hypothesis holds whenever the projected sections
  lie in a discrete `ℤ`-submodule (positive minimal norm, `[src]`
  `discrete_ZLattice_exists_positive_minimum_norm`).
* `faltingsZeta_balanced_norm_pow_le`: the balanced-representative comparison
  `κ·‖rep q‖^{[K:ℚ]} ≤ exp λ(q)`, with `λ` the log-Green height, follows from the same `[src]`
  hypotheses as Z06 (`hGreen`, `hLocalScale`, `hNorm`) via
  `arithmeticBalancedOrbit_L2sq_upper_of_Green`.
* `faltingsZeta_subvariety_summable_of_Green`: Z08 on the actual unit orbits, with only the
  projection data (fibre bound and separation) left.

No heat-operator spectral zeta (`Arch/*Zeta*`) is used (decision 9).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped Pointwise ENNReal NumberField

namespace ArithCoh.Faltings.Zeta

/-- The boundary layer of `A` at scale `ε`: points within `ε` of `A` and within `ε` of `Aᶜ`. -/
def faltingsZetaBoundaryLayer {E : Type*} [PseudoMetricSpace E] (A : Set E) (ε : ℝ) : Set E :=
  {y | (∃ a ∈ A, dist y a ≤ ε) ∧ ∃ c, c ∉ A ∧ dist y c ≤ ε}

theorem faltingsZetaBoundaryLayer_mono {E : Type*} [PseudoMetricSpace E] (A : Set E)
    {ε ε' : ℝ} (h : ε ≤ ε') : faltingsZetaBoundaryLayer A ε ⊆ faltingsZetaBoundaryLayer A ε' := by
  rintro y ⟨⟨a, ha, hya⟩, ⟨c, hc, hyc⟩⟩
  exact ⟨⟨a, ha, hya.trans h⟩, ⟨c, hc, hyc.trans h⟩⟩

section Count

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)

/-- The radius bound `D = Σ‖bᵢ‖ + 1` for the fundamental parallelepiped. -/
def faltingsZetaFdRadius : ℝ := ∑ i, ‖b i‖ + 1

theorem faltingsZetaFdRadius_pos : 0 < faltingsZetaFdRadius b := by
  unfold faltingsZetaFdRadius
  have : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  linarith

theorem faltingsZeta_fd_norm_le {f : E} (hf : f ∈ ZSpan.fundamentalDomain b) :
    ‖f‖ ≤ faltingsZetaFdRadius b := by
  have h := (ZSpan.fract_eq_self (b := b) (x := f)).mpr hf
  have h2 := ZSpan.norm_fract_le b f
  rw [h] at h2
  unfold faltingsZetaFdRadius
  linarith

theorem faltingsZeta_zero_mem_fd : (0 : E) ∈ ZSpan.fundamentalDomain b := by
  rw [ZSpan.mem_fundamentalDomain]
  intro i
  simp

theorem faltingsZeta_mem_translate {x p : E} :
    p ∈ x +ᵥ ZSpan.fundamentalDomain b ↔ -x + p ∈ ZSpan.fundamentalDomain b :=
  Set.mem_vadd_set_iff_neg_vadd_mem

theorem faltingsZeta_translate_dist {x p : E} (hp : p ∈ x +ᵥ ZSpan.fundamentalDomain b) :
    dist p x ≤ faltingsZetaFdRadius b := by
  rw [faltingsZeta_mem_translate] at hp
  rw [dist_eq_norm, show p - x = -x + p by abel]
  exact faltingsZeta_fd_norm_le b hp

theorem faltingsZeta_self_mem_translate (x : E) : x ∈ x +ᵥ ZSpan.fundamentalDomain b := by
  rw [faltingsZeta_mem_translate, neg_add_cancel]
  exact faltingsZeta_zero_mem_fd b

theorem faltingsZeta_translates_disjoint {x y : E}
    (hx : x ∈ Submodule.span ℤ (Set.range b)) (hy : y ∈ Submodule.span ℤ (Set.range b))
    (hxy : x ≠ y) :
    Disjoint (x +ᵥ ZSpan.fundamentalDomain b) (y +ᵥ ZSpan.fundamentalDomain b) := by
  rw [Set.disjoint_left]
  intro p hpx hpy
  rw [faltingsZeta_mem_translate] at hpx hpy
  obtain ⟨v, _, hv⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b p
  have e1 := hv ⟨-x, Submodule.neg_mem _ hx⟩ hpx
  have e2 := hv ⟨-y, Submodule.neg_mem _ hy⟩ hpy
  apply hxy
  have := congrArg (fun z : Submodule.span ℤ (Set.range b) => -(z : E)) (e1.trans e2.symm)
  simpa using this

theorem faltingsZeta_translate_eq_preimage (x : E) :
    x +ᵥ ZSpan.fundamentalDomain b = (fun h => -x + h) ⁻¹' ZSpan.fundamentalDomain b := by
  ext p
  rw [faltingsZeta_mem_translate]
  rfl

theorem faltingsZeta_measure_translate (x : E) :
    μ (x +ᵥ ZSpan.fundamentalDomain b) = μ (ZSpan.fundamentalDomain b) := by
  rw [faltingsZeta_translate_eq_preimage, measure_preimage_add]

theorem faltingsZeta_measurable_translate (x : E) :
    MeasurableSet (x +ᵥ ZSpan.fundamentalDomain b) := by
  rw [faltingsZeta_translate_eq_preimage]
  exact (ZSpan.fundamentalDomain_measurableSet b).preimage (measurable_const_add _)

theorem faltingsZeta_fd_measure_lt_top : μ (ZSpan.fundamentalDomain b) < ∞ :=
  (ZSpan.fundamentalDomain_isBounded b).measure_lt_top

/-- **Packing.** A finite set of lattice points whose translates lie in `B` (finite measure)
has `#Q · μ(F) ≤ μ(B)`. -/
theorem faltingsZeta_packing (Q : Finset E) (hQ : ∀ x ∈ Q, x ∈ Submodule.span ℤ (Set.range b))
    (B : Set E) (hB : μ B ≠ ∞) (hsub : ∀ x ∈ Q, x +ᵥ ZSpan.fundamentalDomain b ⊆ B) :
    (Q.card : ℝ) * μ.real (ZSpan.fundamentalDomain b) ≤ μ.real B := by
  have hU : μ (⋃ x ∈ Q, x +ᵥ ZSpan.fundamentalDomain b) =
      ∑ x ∈ Q, μ (x +ᵥ ZSpan.fundamentalDomain b) :=
    measure_biUnion_finset
      (fun x hx y hy hxy => faltingsZeta_translates_disjoint b (hQ x hx) (hQ y hy) hxy)
      (fun x _ => faltingsZeta_measurable_translate b x)
  simp_rw [faltingsZeta_measure_translate μ b, Finset.sum_const, nsmul_eq_mul] at hU
  have hle : μ (⋃ x ∈ Q, x +ᵥ ZSpan.fundamentalDomain b) ≤ μ B :=
    measure_mono (Set.iUnion₂_subset hsub)
  rw [hU] at hle
  have hF := (faltingsZeta_fd_measure_lt_top μ b).ne
  have h := ENNReal.toReal_mono hB hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h

/-- A set of lattice points whose translates lie in a set of finite measure is finite, with
`#P · μ(F) ≤ μ(B)`. -/
theorem faltingsZeta_packing_set (P : Set E) (hP : ∀ x ∈ P, x ∈ Submodule.span ℤ (Set.range b))
    (B : Set E) (hB : μ B ≠ ∞) (hsub : ∀ x ∈ P, x +ᵥ ZSpan.fundamentalDomain b ⊆ B) :
    P.Finite ∧ (P.ncard : ℝ) * μ.real (ZSpan.fundamentalDomain b) ≤ μ.real B := by
  have hFpos : 0 < μ.real (ZSpan.fundamentalDomain b) := by
    have h0 := ZSpan.measure_fundamentalDomain_ne_zero b (μ := μ)
    exact ENNReal.toReal_pos h0 (faltingsZeta_fd_measure_lt_top μ b).ne
  have hFin : P.Finite := by
    by_contra hInf
    obtain ⟨n, hn⟩ := exists_nat_gt (μ.real B / μ.real (ZSpan.fundamentalDomain b))
    obtain ⟨Q, hQ, hcard⟩ := Set.Infinite.exists_subset_card_eq hInf n
    have h := faltingsZeta_packing μ b Q (fun x hx => hP x (hQ hx)) B hB
      (fun x hx => hsub x (hQ hx))
    rw [hcard] at h
    rw [div_lt_iff₀ hFpos] at hn
    linarith
  refine ⟨hFin, ?_⟩
  have h := faltingsZeta_packing μ b hFin.toFinset (fun x hx => hP x (by simpa using hx)) B hB
    (fun x hx => hsub x (by simpa using hx))
  rwa [← Set.ncard_eq_toFinset_card _ hFin] at h

/-- **The lattice count with error, unscaled.** For bounded measurable `A`,
`|#(L ∩ A)·μ(F) − μ(A)| ≤ μ(layer(A, 2D))`. -/
theorem faltingsZeta_card_sub_volume_le (A : Set E) (hA : Bornology.IsBounded A)
    (hAm : MeasurableSet A) :
    ({x | x ∈ Submodule.span ℤ (Set.range b) ∧ x ∈ A} : Set E).Finite ∧
      |(({x | x ∈ Submodule.span ℤ (Set.range b) ∧ x ∈ A} : Set E).ncard : ℝ) *
          μ.real (ZSpan.fundamentalDomain b) - μ.real A| ≤
        μ.real (faltingsZetaBoundaryLayer A (2 * faltingsZetaFdRadius b)) := by
  set D := faltingsZetaFdRadius b with hD
  have hD0 : 0 < D := faltingsZetaFdRadius_pos b
  set Lb : Set E := (Submodule.span ℤ (Set.range b) : Set E) with hLb
  set P : Set E := {x | x ∈ Submodule.span ℤ (Set.range b) ∧ x ∈ A} with hPdef
  set P' : Set E := {x | x ∈ Submodule.span ℤ (Set.range b) ∧ ((x +ᵥ ZSpan.fundamentalDomain b) ∩ A).Nonempty}
    with hP'def
  set Lay := faltingsZetaBoundaryLayer A (2 * D) with hLay
  -- the neighbourhood of `A` of radius `2D` is bounded
  set Nb : Set E := {y | ∃ a ∈ A, dist y a ≤ 2 * D} with hNb
  have hNbB : Bornology.IsBounded Nb := by
    obtain ⟨R, hR⟩ := hA.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R + 2 * D)).subset ?_
    rintro y ⟨a, ha, hya⟩
    have := hR ha
    rw [Metric.mem_closedBall] at this ⊢
    linarith [dist_triangle y a 0]
  have hNbFin : μ Nb ≠ ∞ := hNbB.measure_lt_top.ne
  have hLaySub : Lay ⊆ Nb := fun y hy => hy.1
  have hLayFin : μ Lay ≠ ∞ := ne_top_of_le_ne_top hNbFin (measure_mono hLaySub)
  have hAFin : μ A ≠ ∞ := hA.measure_lt_top.ne
  -- P' : translates lie in `Nb`
  have hP'sub : ∀ x ∈ P', x +ᵥ ZSpan.fundamentalDomain b ⊆ Nb := by
    rintro x ⟨_, y, hyx, hyA⟩ p hp
    refine ⟨y, hyA, ?_⟩
    calc dist p y ≤ dist p x + dist x y := dist_triangle _ _ _
      _ ≤ D + D := add_le_add (faltingsZeta_translate_dist b hp)
          (by rw [dist_comm]; exact faltingsZeta_translate_dist b hyx)
      _ = 2 * D := by ring
  obtain ⟨hP'fin, -⟩ := faltingsZeta_packing_set μ b P' (fun x hx => hx.1) Nb hNbFin hP'sub
  have hPP' : P ⊆ P' := fun x hx => ⟨hx.1, x, faltingsZeta_self_mem_translate b x, hx.2⟩
  have hPfin : P.Finite := hP'fin.subset hPP'
  refine ⟨hPfin, ?_⟩
  -- upper bound
  have hPsub : ∀ x ∈ P, x +ᵥ ZSpan.fundamentalDomain b ⊆ A ∪ Lay := by
    rintro x ⟨_, hxA⟩ p hp
    by_cases hpA : p ∈ A
    · exact Or.inl hpA
    · right
      have hd := faltingsZeta_translate_dist b hp
      exact ⟨⟨x, hxA, by linarith⟩, ⟨p, hpA, by rw [dist_self]; linarith⟩⟩
  have hUnionFin : μ (A ∪ Lay) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hAFin, hLayFin⟩) (measure_union_le _ _)
  have hUpper := (faltingsZeta_packing_set μ b P (fun x hx => hx.1) (A ∪ Lay) hUnionFin
    hPsub).2
  have hUnionLe : μ.real (A ∪ Lay) ≤ μ.real A + μ.real Lay :=
    measureReal_union_le _ _
  -- lower bound: cover `A`
  have hcover : A ⊆ ⋃ x ∈ hP'fin.toFinset, x +ᵥ ZSpan.fundamentalDomain b := by
    intro y hy
    obtain ⟨v, hv, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b y
    have hmem : y ∈ (-(v : E)) +ᵥ ZSpan.fundamentalDomain b := by
      rw [faltingsZeta_mem_translate, neg_neg]
      exact hv
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
    exact ⟨-(v : E), ⟨Submodule.neg_mem _ v.2, y, hmem, hy⟩, hmem⟩
  have hAle : μ.real A ≤ (P'.ncard : ℝ) * μ.real (ZSpan.fundamentalDomain b) := by
    have hU : μ (⋃ x ∈ hP'fin.toFinset, x +ᵥ ZSpan.fundamentalDomain b) = ∑ x ∈ hP'fin.toFinset, μ (x +ᵥ ZSpan.fundamentalDomain b) :=
      measure_biUnion_finset
        (fun x hx y hy hxy => faltingsZeta_translates_disjoint b
          ((hP'fin.mem_toFinset.mp hx).1) ((hP'fin.mem_toFinset.mp hy).1) hxy)
        (fun x _ => faltingsZeta_measurable_translate b x)
    simp_rw [faltingsZeta_measure_translate μ b, Finset.sum_const, nsmul_eq_mul] at hU
    have hle := measure_mono (μ := μ) hcover
    rw [hU] at hle
    have hfin : (hP'fin.toFinset.card : ℝ≥0∞) * μ (ZSpan.fundamentalDomain b) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (faltingsZeta_fd_measure_lt_top μ b).ne
    have h := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Set.ncard_eq_toFinset_card _ hP'fin] at h
    exact h
  -- the extra points `P' \ P` have translates inside the layer
  have hExtra : ∀ x ∈ P' \ P, x +ᵥ ZSpan.fundamentalDomain b ⊆ Lay := by
    rintro x ⟨⟨hxL, y, hyx, hyA⟩, hxP⟩ p hp
    have hxA : x ∉ A := fun h => hxP ⟨hxL, h⟩
    have h1 := faltingsZeta_translate_dist b hp
    have h2 : dist x y ≤ D := by rw [dist_comm]; exact faltingsZeta_translate_dist b hyx
    exact ⟨⟨y, hyA, by linarith [dist_triangle p x y]⟩, ⟨x, hxA, by linarith⟩⟩
  have hExtraLe := (faltingsZeta_packing_set μ b (P' \ P) (fun x hx => hx.1.1) Lay hLayFin
    hExtra).2
  have hcard : (P'.ncard : ℝ) ≤ P.ncard + (P' \ P).ncard := by
    have h := Set.ncard_le_ncard_diff_add_ncard P' P hPfin
    have : ((P' \ P).ncard + P.ncard : ℕ) = P.ncard + (P' \ P).ncard := by ring
    exact_mod_cast (h.trans this.le)
  have hFnn : 0 ≤ μ.real (ZSpan.fundamentalDomain b) := measureReal_nonneg
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hcard hFnn]
  · linarith

theorem faltingsZetaBoundaryLayer_smul (A : Set E) {R : ℝ} (hR : 0 < R) (ε : ℝ) :
    faltingsZetaBoundaryLayer (R • A) ε = R • faltingsZetaBoundaryLayer A (ε / R) := by
  have hRne : R ≠ 0 := hR.ne'
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hRne]
  simp only [faltingsZetaBoundaryLayer, Set.mem_setOf_eq]
  have key : ∀ z : E, dist y z ≤ ε ↔ dist (R⁻¹ • y) (R⁻¹ • z) ≤ ε / R := by
    intro z
    rw [dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div,
      div_le_div_iff_of_pos_right hR]
  constructor
  · rintro ⟨⟨a, ha, hya⟩, ⟨c, hc, hyc⟩⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hRne] at ha
    refine ⟨⟨R⁻¹ • a, ha, (key a).mp hya⟩, ⟨R⁻¹ • c, ?_, (key c).mp hyc⟩⟩
    rwa [Set.mem_smul_set_iff_inv_smul_mem₀ hRne] at hc
  · rintro ⟨⟨a, ha, hya⟩, ⟨c, hc, hyc⟩⟩
    refine ⟨⟨R • a, Set.smul_mem_smul_set ha, ?_⟩, ⟨R • c, ?_, ?_⟩⟩
    · rw [key, inv_smul_smul₀ hRne]; exact hya
    · rwa [Set.mem_smul_set_iff_inv_smul_mem₀ hRne, inv_smul_smul₀ hRne]
    · rw [key, inv_smul_smul₀ hRne]; exact hyc

theorem faltingsZeta_measureReal_smul (X : Set E) {R : ℝ} (hR : 0 < R) :
    μ.real (R • X) = R ^ Module.finrank ℝ E * μ.real X := by
  rw [measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (abs_nonneg _), abs_of_pos (pow_pos hR _)]
  rfl

/-- **The lattice count with error.** If the boundary layer of a bounded measurable `S` has
`μ(layer(S, ε)) ≤ K·(ε + ε^N)` (`N = dim E ≥ 1`), then for `R ≥ 1`
`|#(L ∩ R•S)·μ(F) − μ(S)·R^N| ≤ C·R^{N−1}`. -/
theorem faltingsZeta_lattice_count_error (S : Set E) (hS : Bornology.IsBounded S)
    (hSm : MeasurableSet S) (hN : 1 ≤ Module.finrank ℝ E) (Kb : ℝ)
    (hLayer : ∀ ε : ℝ, 0 < ε →
      μ.real (faltingsZetaBoundaryLayer S ε) ≤ Kb * (ε + ε ^ Module.finrank ℝ E)) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      ({x | x ∈ Submodule.span ℤ (Set.range b) ∧ x ∈ R • S} : Set E).Finite ∧
      |(({x | x ∈ Submodule.span ℤ (Set.range b) ∧ x ∈ R • S} : Set E).ncard : ℝ) *
          μ.real (ZSpan.fundamentalDomain b) - μ.real S * R ^ Module.finrank ℝ E| ≤
        C * R ^ (Module.finrank ℝ E - 1) := by
  set N := Module.finrank ℝ E with hNdef
  set D := faltingsZetaFdRadius b
  have hD0 : 0 < D := faltingsZetaFdRadius_pos b
  refine ⟨Kb * (2 * D + (2 * D) ^ N), fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRS : Bornology.IsBounded (R • S) := hS.smul₀ R
  have hRSm : MeasurableSet (R • S) := hSm.const_smul₀ R
  obtain ⟨hfin, hbound⟩ := faltingsZeta_card_sub_volume_le μ b (R • S) hRS hRSm
  refine ⟨hfin, ?_⟩
  rw [faltingsZeta_measureReal_smul μ S hR0, faltingsZetaBoundaryLayer_smul S hR0,
    faltingsZeta_measureReal_smul μ _ hR0] at hbound
  have hε : 0 < 2 * D / R := by positivity
  have hL := hLayer _ hε
  have hRN : R ^ N = R * R ^ (N - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hRN1 : 1 ≤ R ^ (N - 1) := one_le_pow₀ hR
  have hPowDiv : (2 * D / R) ^ N * R ^ N = (2 * D) ^ N := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hR0.ne')]
  have hKb : 0 ≤ Kb := by
    have h1 := hLayer 1 one_pos
    have h2 : 0 ≤ μ.real (faltingsZetaBoundaryLayer S 1) := measureReal_nonneg
    nlinarith [h1, h2, (show (0:ℝ) < 1 + 1 ^ N by positivity)]
  calc _ ≤ R ^ N * μ.real (faltingsZetaBoundaryLayer S (2 * D / R)) := by
        rw [mul_comm (μ.real S)]; exact hbound
    _ ≤ R ^ N * (Kb * (2 * D / R + (2 * D / R) ^ N)) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = Kb * (2 * D * R ^ (N - 1) + (2 * D) ^ N) := by
        rw [← hPowDiv, hRN]
        field_simp
    _ ≤ Kb * (2 * D * R ^ (N - 1) + (2 * D) ^ N * R ^ (N - 1)) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hRN1
    _ = Kb * (2 * D + (2 * D) ^ N) * R ^ (N - 1) := by ring

end Count

/-! ## The orbit count from a fundamental region -/

section Region

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)

/-- **The geometric input for M21c.** `S` is a bounded measurable fundamental region of
positive volume with an `O(ε + ε^N)` boundary layer, and orbits of weight `≤ T` correspond
`w`-to-one to lattice points of `T^{1/d}•S`. -/
structure FaltingsZetaUnitFundamentalRegion {Q : Type*} (wq : Q → ℝ) (S : Set E) (d w : ℕ) :
    Prop where
  pos : ∀ q, 0 < wq q
  finite : ∀ T : ℝ, ({q | wq q ≤ T} : Set Q).Finite
  bounded : Bornology.IsBounded S
  measurable : MeasurableSet S
  volume_pos : 0 < μ.real S
  layer : ∃ Kb : ℝ, ∀ ε : ℝ, 0 < ε →
    μ.real (faltingsZetaBoundaryLayer S ε) ≤ Kb * (ε + ε ^ Module.finrank ℝ E)
  count : ∀ T : ℝ, 1 ≤ T →
    (w : ℝ) * (({q | wq q ≤ T} : Set Q).ncard : ℝ) =
      (({x | x ∈ Submodule.span ℤ (Set.range b) ∧ x ∈ (T ^ ((d : ℝ)⁻¹)) • S} : Set E).ncard : ℝ)

theorem faltingsZeta_fd_measureReal_pos : 0 < μ.real (ZSpan.fundamentalDomain b) :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b (μ := μ))
    (faltingsZeta_fd_measure_lt_top μ b).ne

/-- **Reduction.** A fundamental region gives the power-saving count with
`c = μ(S)/(w·μ(F))`, exponent `n` and error exponent `n − 1/d`, when `dim E = n·d`. -/
theorem FaltingsZetaUnitFundamentalRegion.powerSavingCount {Q : Type*} {wq : Q → ℝ}
    {S : Set E} {d w n : ℕ} (h : FaltingsZetaUnitFundamentalRegion μ b wq S d w)
    (hd : 0 < d) (hw : 0 < w) (hn : 0 < n) (hdim : Module.finrank ℝ E = n * d) :
    FaltingsZetaPowerSavingCount wq
      (μ.real S / (w * μ.real (ZSpan.fundamentalDomain b))) n (n - (d : ℝ)⁻¹) := by
  have hFpos := faltingsZeta_fd_measureReal_pos μ b
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : 1 ≤ Module.finrank ℝ E := by
    rw [hdim]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨Kb, hKb⟩ := h.layer
  obtain ⟨C, hC⟩ := faltingsZeta_lattice_count_error μ b S h.bounded h.measurable hN Kb hKb
  refine ⟨⟨h.pos, h.finite⟩, div_pos h.volume_pos (mul_pos hwR hFpos),
    by exact_mod_cast hn, by
      have : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr hdR
      linarith, C / (w * μ.real (ZSpan.fundamentalDomain b)), ?_⟩
  intro T hT
  have hT0 : 0 < T := by linarith
  set R : ℝ := T ^ ((d : ℝ)⁻¹) with hRdef
  have hR1 : 1 ≤ R := Real.one_le_rpow hT (by positivity)
  obtain ⟨-, hbd⟩ := hC R hR1
  have hRN : R ^ Module.finrank ℝ E = T ^ (n : ℝ) := by
    rw [hdim, hRdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1
    push_cast
    field_simp
  have hRN1 : R ^ (Module.finrank ℝ E - 1) = T ^ ((n : ℝ) - (d : ℝ)⁻¹) := by
    rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1
    rw [Nat.cast_sub hN, hdim]
    push_cast
    field_simp
  rw [hRN, hRN1, ← h.count T hT] at hbd
  unfold faltingsZetaCount
  have hpos : 0 < (w : ℝ) * μ.real (ZSpan.fundamentalDomain b) := mul_pos hwR hFpos
  have key : (({q | wq q ≤ T} : Set Q).ncard : ℝ) -
      μ.real S / (w * μ.real (ZSpan.fundamentalDomain b)) * T ^ (n : ℝ) =
      ((w : ℝ) * (({q | wq q ≤ T} : Set Q).ncard : ℝ) * μ.real (ZSpan.fundamentalDomain b) -
        μ.real S * T ^ (n : ℝ)) / (w * μ.real (ZSpan.fundamentalDomain b)) := by
    field_simp
  rw [key, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc _ ≤ C * T ^ ((n : ℝ) - (d : ℝ)⁻¹) := hbd
    _ = C / (w * μ.real (ZSpan.fundamentalDomain b)) * T ^ ((n : ℝ) - (d : ℝ)⁻¹) *
          (w * μ.real (ZSpan.fundamentalDomain b)) := by
        field_simp

end Region

/-! ## Back to the fixed-class series -/

section FixedClass

open ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)

/-- **M21c reduction of `FaltingsZetaUnitOrbitCount`.** A fundamental region for the unit
orbits (with weights `exp λ`), with `d = [K:ℚ]` and `dim E = n·d`, gives the orbit count with
`δ = 1/[K:ℚ]`. -/
theorem faltingsZetaUnitOrbitCount_of_fundamentalRegion
    (localLog : {f : M // f ≠ 0} → NumberField.InfinitePlace K → ℝ) {S : Set E} {w n : ℕ}
    (h : FaltingsZetaUnitFundamentalRegion μ b
      (fun q => Real.exp (faltingsZetaOrbitHeight localLog q)) S (Module.finrank ℚ K) w)
    (hw : 0 < w) (hn : 0 < n) (hdim : Module.finrank ℝ E = n * Module.finrank ℚ K) :
    FaltingsZetaUnitOrbitCount localLog n := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact ⟨_, _, inv_pos.mpr (by exact_mod_cast hd), h.powerSavingCount μ b hd hw hn hdim⟩

/-- **Z07 from the fundamental region:** continuation to `Re s > (n − δ)/r` with a simple pole
at `s₀ = n/r` and positive residue. -/
theorem faltingsZeta_fixedClass_meromorphic_of_fundamentalRegion
    (localLog : {f : M // f ≠ 0} → NumberField.InfinitePlace K → ℝ) {S : Set E} {w n : ℕ}
    (h : FaltingsZetaUnitFundamentalRegion μ b
      (fun q => Real.exp (faltingsZetaOrbitHeight localLog q)) S (Module.finrank ℚ K) w)
    (hw : 0 < w) (hn : 0 < n) (hdim : Module.finrank ℝ E = n * Module.finrank ℚ K)
    {r : ℝ} (hr : 0 < r) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      (∀ s : ℂ, (n : ℝ) / r < s.re →
        Summable (fun q => ‖Complex.exp (-(s * r) * faltingsZetaOrbitHeight localLog q)‖)) ∧
      (∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | ((n : ℝ) - δ) / r < s.re} ∧
        ∀ s : ℂ, (n : ℝ) / r < s.re →
          faltingsZetaFixedClassSeries localLog r s =
            (((n : ℝ) * c / r : ℝ) : ℂ) / (s - ((n : ℝ) / r : ℝ)) + G s) ∧
      0 < (n : ℝ) * c / r ∧
      Tendsto (fun s => (s - ((n : ℝ) / r : ℝ)) * faltingsZetaFixedClassSeries localLog r s)
        (𝓝[{s : ℂ | (n : ℝ) / r < s.re}] (((n : ℝ) / r : ℝ) : ℂ))
        (𝓝 (((n : ℝ) * c / r : ℝ) : ℂ)) :=
  faltingsZeta_fixedClass_meromorphic_of_orbitCount localLog hr
    (faltingsZetaUnitOrbitCount_of_fundamentalRegion μ b localLog h hw hn hdim)

end FixedClass

/-! ## Hypotheses of Z08 discharged -/

section Discharge

open ArithCoh.Faltings.Calculus

/-- Separation from discreteness: sections projecting into a discrete `ℤ`-submodule have
`μ`-separated images for some `μ > 0`. -/
theorem faltingsZeta_sep_of_discrete {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (S : Set V) (π : V →ₗ[ℝ] W) (Λ' : Submodule ℤ W) [DiscreteTopology Λ']
    (hπ : ∀ x ∈ S, π x ∈ Λ') :
    ∃ μsep : ℝ, 0 < μsep ∧
      ∀ x ∈ S, ∀ y ∈ S, π x ≠ π y → μsep ≤ dist (π x) (π y) := by
  obtain ⟨m, hm, hmin⟩ := discrete_ZLattice_exists_positive_minimum_norm Λ'
  refine ⟨m, hm, fun x hx y hy hxy => ?_⟩
  have hmem : π x - π y ∈ Λ' := Λ'.sub_mem (hπ x hx) (hπ y hy)
  have hne : (⟨π x - π y, hmem⟩ : Λ') ≠ 0 := by
    intro h0
    apply hxy
    have := congrArg Subtype.val h0
    simpa [sub_eq_zero] using this
  have := hmin _ hne
  rw [dist_eq_norm]
  simpa using this

/-- Lipschitz bound for a continuous linear projection. -/
theorem faltingsZeta_lipschitz_of_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (π : V →L[ℝ] W) :
    ∀ x, ‖π x‖ ≤ ‖π‖ * ‖x‖ := fun x => π.le_opNorm x

variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (L : Submodule ℤ V) [Module (𝓞 K) L]

/-- **Balanced-representative comparison** from the Z06 hypotheses (`hGreen`, `hLocalScale`,
`hNorm`): `κ·‖rep q‖^{[K:ℚ]} ≤ exp λ(q)`, with `λ` the log-Green height and
`κ = exp(−[K:ℚ]·(d·B + (#S∞ + 1)·R_K))`. -/
theorem faltingsZeta_balanced_norm_pow_le
    (localL2Log logGreenMean : {f : L // f ≠ 0} → NumberField.InfinitePlace K → ℝ) (d B : ℝ)
    (hGreen : ∀ (f : {f : L // f ≠ 0}) (v : NumberField.InfinitePlace K),
      localL2Log f v ≤ logGreenMean f v + d * B)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ) (f : {f : L // f ≠ 0}) (v : NumberField.InfinitePlace K),
      localL2Log (u • f) v = localL2Log f v + Real.log (v (u : K)))
    (hNorm : ∀ f : {f : L // f ≠ 0},
      arithmeticWeightedL2Square localL2Log f / (Module.finrank ℚ K : ℝ) = ‖f.val‖ ^ 2)
    (q : arithmeticSectionUnitOrbits (K := K) (M := L)) :
    Real.exp (-((Module.finrank ℚ K : ℝ) * (d * B +
        ((Fintype.card (NumberField.InfinitePlace K) + 1 : ℕ) : ℝ) *
          numberFieldUnitLogRadius K))) *
      ‖(((arithBalancedUnitOrbitRep localL2Log q).val : L) : V)‖ ^ Module.finrank ℚ K ≤
    Real.exp (faltingsZetaOrbitHeight logGreenMean q) := by
  have hkpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hUp := arithmeticBalancedOrbit_L2sq_upper_of_Green localL2Log logGreenMean d B hGreen
    hLocalScale q
  have h1 := hNorm (arithBalancedUnitOrbitRep localL2Log q)
  have hlam : faltingsZetaOrbitHeight logGreenMean q =
      weightedInfiniteLogMass K (logGreenMean (arithmeticSectionOrbitRep q)) := rfl
  rw [hlam]
  generalize arithBalancedUnitOrbitRep localL2Log q = f at hUp h1 ⊢
  generalize weightedInfiniteLogMass K (logGreenMean (arithmeticSectionOrbitRep q)) = lam
    at hUp ⊢
  generalize ((Fintype.card (NumberField.InfinitePlace K) + 1 : ℕ) : ℝ) *
    numberFieldUnitLogRadius K = R0 at hUp ⊢
  have hnormEq : ‖(((f.val : L) : V))‖ = ‖f.val‖ := rfl
  rw [hnormEq]
  set k : ℝ := (Module.finrank ℚ K : ℝ) with hk
  set X : ℝ := lam / k + d * B + R0 with hX
  have hsq : ‖f.val‖ ^ 2 ≤ Real.exp (2 * X) := by
    rw [← h1, div_le_iff₀ hkpos, mul_comm]
    exact hUp
  have hnorm : ‖f.val‖ ≤ Real.exp X := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), show 2 * X = X + X by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos X).le] at h
  have hpow : ‖f.val‖ ^ Module.finrank ℚ K ≤ Real.exp (k * X) := by
    calc ‖f.val‖ ^ Module.finrank ℚ K ≤ (Real.exp X) ^ Module.finrank ℚ K :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm _
      _ = Real.exp (k * X) := by rw [← Real.exp_nat_mul]
  have hkX : k * X = lam + k * (d * B + R0) := by
    rw [hX]; field_simp; ring
  calc Real.exp (-(k * (d * B + R0))) * ‖f.val‖ ^ Module.finrank ℚ K
      ≤ Real.exp (-(k * (d * B + R0))) * Real.exp (k * X) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp lam := by rw [← Real.exp_add, hkX]; ring_nf

/-- **Z08 on the actual unit orbits** (log-Green height): the sum over orbits whose balanced
representative lies in `Ssub` converges for `Re s > m/r`. The remaining inputs are the Z06
hypotheses and the projection data: fibre bound (`FaltingsZetaSubvarietyFiniteProjection` via
`faltingsZeta_fibre_bound_transfer`) and separation (`faltingsZeta_sep_of_discrete`). -/
theorem faltingsZeta_subvariety_summable_of_Green {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (localL2Log logGreenMean : {f : L // f ≠ 0} → NumberField.InfinitePlace K → ℝ) (d B : ℝ)
    (hGreen : ∀ (f : {f : L // f ≠ 0}) (v : NumberField.InfinitePlace K),
      localL2Log f v ≤ logGreenMean f v + d * B)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ) (f : {f : L // f ≠ 0}) (v : NumberField.InfinitePlace K),
      localL2Log (u • f) v = localL2Log f v + Real.log (v (u : K)))
    (hNorm : ∀ f : {f : L // f ≠ 0},
      arithmeticWeightedL2Square localL2Log f / (Module.finrank ℚ K : ℝ) = ‖f.val‖ ^ 2)
    (Ssub : Set V) (m : ℕ) (hm : 0 < m)
    (π : V → W) (Lπ : ℝ) (hLπ : 0 ≤ Lπ) (hπ : ∀ x, ‖π x‖ ≤ Lπ * ‖x‖)
    (μsep : ℝ) (hμsep : 0 < μsep)
    (hsep : ∀ x ∈ Ssub, ∀ y ∈ Ssub, π x ≠ π y → μsep ≤ dist (π x) (π y))
    (δ : ℕ) (hfib : ∀ y : W, ({x | x ∈ Ssub ∧ π x = y} : Set V).Finite ∧
      ({x | x ∈ Ssub ∧ π x = y} : Set V).ncard ≤ δ)
    (hdim : Module.finrank ℝ W = m * Module.finrank ℚ K)
    {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : (m : ℝ) / r < s.re) :
    Summable (fun q : {q : arithmeticSectionUnitOrbits (K := K) (M := L) //
        (((arithBalancedUnitOrbitRep localL2Log q).val : L) : V) ∈ Ssub} =>
      ‖Complex.exp (-(s * r) * faltingsZetaOrbitHeight logGreenMean q.val)‖) := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  let Qs := {q : arithmeticSectionUnitOrbits (K := K) (M := L) //
    (((arithBalancedUnitOrbitRep localL2Log q).val : L) : V) ∈ Ssub}
  let repV : Qs → V := fun q => (((arithBalancedUnitOrbitRep localL2Log q.val).val : L) : V)
  have hinj : Function.Injective repV := by
    intro q₁ q₂ h
    have h1 : (arithBalancedUnitOrbitRep localL2Log q₁.val).val =
        (arithBalancedUnitOrbitRep localL2Log q₂.val).val := Subtype.ext h
    have h2 := arithBalancedUnitOrbitRep_injective localL2Log (Subtype.ext h1)
    exact Subtype.ext h2
  have hcomp : ∀ q : Qs, Real.exp (-((Module.finrank ℚ K : ℝ) * (d * B +
        ((Fintype.card (NumberField.InfinitePlace K) + 1 : ℕ) : ℝ) *
          numberFieldUnitLogRadius K))) * ‖repV q‖ ^ Module.finrank ℚ K ≤
      Real.exp (faltingsZetaOrbitHeight logGreenMean q.val) := fun q =>
    faltingsZeta_balanced_norm_pow_le L localL2Log logGreenMean d B hGreen hLocalScale hNorm q.val
  exact faltingsZeta_subvariety_summable (V := V) (W := W) (Q := Qs)
    (fun q => faltingsZetaOrbitHeight logGreenMean q.val) repV hinj Ssub (fun q => q.2)
    _ (Real.exp_pos _) (Module.finrank ℚ K) m hd hm hcomp π Lπ hLπ hπ μsep hμsep hsep δ hfib
    hdim hr hs

end Discharge

end ArithCoh.Faltings.Zeta
