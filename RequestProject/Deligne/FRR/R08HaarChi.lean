import RequestProject.Deligne.FRR.R08Coordinates
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # R08 (X01): FRR's Haar χ of `H⁰ − H¹` in covolume and Arakelov-degree form (worker wF2)

`frrR08HaarChiExpr b0 b1 c` is FRR's `originalPointNormHaarChi` (OriginalPointNormHaarDensityContinuation)
for arbitrary `O_K`-modules `H⁰`, `H¹`, `K`-bases `b0`, `b1` of `K ⊗ Hⁱ` and density `c`
(FRR: `c = originalPointHaarDensity = Π_w ν_w(ε_w)^{m_w}`); `frrR08BaseCovolume` is
`originalBaseHaarCovolume = actualRRBaseCovolume = √|d_K|` (`frrR08BaseCovolume_eq`).

For `H⁰` finitely generated and `H¹` torsion (R08: `n ≫ 0`):
* `frrR08_isTorsion_of_finite`: a finite `O_K`-module is torsion (FRR's `hfin` gives `hT1`);
* `frrR08_covolume_coordMap`: `covol(H⁰, c·2^{r₂ n₀}vol) = c · N(det H⁰_free) · √|d_K|^{n₀}`;
* **`frrR08HaarChiExpr_eq_detDegree`**: `χ' = deĝ(det H⁰) + log #H⁰_tors − log #H¹`, with
  `frrR08DetDegree b0 c = −log N(det H⁰_free) − log c`;
* **`frrR08_covolume_eq_exp_haarChiExpr`**:
  `covol(H⁰) = #H⁰_tors · exp(−χ' − log #H¹ + n₀ log covol O_K)` (FRR's `covolume_eq`, with the
  `#H⁰_tors` factor that FRR's field omits; it is `1` iff `H⁰` is torsion free).
-/
noncomputable section
open NumberField MeasureTheory Module
open scoped BigOperators Matrix nonZeroDivisors Classical TensorProduct

namespace ArithCoh.Deligne.FRR

variable {K : Type*} [Field K] [NumberField K]

/-- FRR's `actualRRBaseCovolume` / `originalBaseHaarCovolume`: `covol(O_K, 2^{r₂} vol)`. -/
def frrR08BaseCovolume (K : Type*) [Field K] [NumberField K] : ℝ :=
  ZLattice.covolume (E := mixedEmbedding.mixedSpace K)
    (mixedEmbedding.idealLattice K (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
    (ENNReal.ofReal ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) • volume)

theorem frrR08BaseCovolume_eq : frrR08BaseCovolume K = √|(discr K : ℝ)| := by
  rw [frrR08BaseCovolume, frrR08_covolume_smul _ _ _ (by positivity),
    mixedEmbedding.covolume_idealLattice]
  simp only [Units.val_one, map_one, Rat.cast_one, one_mul, inv_pow]
  have h2 : (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K ≠ 0 := by positivity
  field_simp

/-- A finite `O_K`-module is torsion (killed by its additive orders). -/
theorem frrR08_isTorsion_of_finite (H : Type*) [AddCommGroup H] [Module (𝓞 K) H] [Finite H] :
    Module.IsTorsion (𝓞 K) H := by
  intro x
  have h0 : addOrderOf x ≠ 0 := (isOfFinAddOrder_of_finite x).addOrderOf_pos.ne'
  have hmem : ((addOrderOf x : ℕ) : 𝓞 K) ∈ (𝓞 K)⁰ :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr h0)
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [Submonoid.smul_def, Nat.cast_smul_eq_nsmul, addOrderOf_nsmul_eq_zero]

/-- The torsion of a finitely generated `O_K`-module is finite. -/
theorem frrR08_torsion_finite (H : Type*) [AddCommGroup H] [Module (𝓞 K) H]
    [Module.Finite (𝓞 K) H] : Finite (Submodule.torsion (𝓞 K) H) := by
  let T := Submodule.torsion (𝓞 K) H
  have hTfg : Module.Finite (𝓞 K) T := Module.Finite.of_injective T.subtype Subtype.val_injective
  let I := Module.annihilator (𝓞 K) T
  obtain ⟨a, ha, ha0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (Submodule.torsion_isTorsion (R := 𝓞 K) (M := H))
  have hI : I ≠ ⊥ := by
    intro h
    have hmem : a ∈ I := by simpa only [Submodule.annihilator_top] using ha
    rw [h, Ideal.mem_bot] at hmem
    exact (nonZeroDivisors.ne_zero ha0) hmem
  letI : Finite ((𝓞 K) ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  have hT := Module.isTorsionBySet_annihilator (𝓞 K) T
  letI : Module ((𝓞 K) ⧸ I) T := hT.module
  haveI : IsScalarTower (𝓞 K) ((𝓞 K) ⧸ I) T := hT.isScalarTower
  haveI : Module.Finite ((𝓞 K) ⧸ I) T := Module.Finite.of_restrictScalars_finite (𝓞 K) _ T
  exact Module.finite_of_finite ((𝓞 K) ⧸ I)

variable {H0 H1 : Type*} [AddCommGroup H0] [Module (𝓞 K) H0] [AddCommGroup H1] [Module (𝓞 K) H1]
  {n0 n1 : ℕ}

/-- FRR's `originalPointNormHaarChi` for arbitrary data: `H⁰`, `H¹` with `K`-bases `b0`, `b1` of
the generic fibres and a density `c` on `(K ⊗ ℝ)^{n0}` (FRR: `c = Π_w ν_w(ε_w)^{m_w}`). -/
def frrR08HaarChiExpr (b0 : Basis (Fin n0) K (K ⊗[𝓞 K] H0)) (b1 : Basis (Fin n1) K (K ⊗[𝓞 K] H1))
    (c : ℝ) : ℝ :=
  -Real.log (ZLattice.covolume (E := frrR08MixedPi K n0) (LinearMap.range (frrR08CoordMap b0))
      (ENNReal.ofReal c • frrR08RefHaar K n0) / (Nat.card (Submodule.torsion (𝓞 K) H0) : ℝ)) +
    Real.log (ZLattice.covolume (E := frrR08MixedPi K n1) (LinearMap.range (frrR08CoordMap b1))
      (frrR08RefHaar K n1) / (Nat.card (Submodule.torsion (𝓞 K) H1) : ℝ)) +
    ((n0 : ℝ) - n1) * Real.log (frrR08BaseCovolume K)

/-- **`deĝ(det H⁰)`** for the metric of density `c` in the frame `b0`:
`−log N(det(H⁰/H⁰_tors)) − log c` (`det H⁰_free = det(M)·ε`, `log ‖ε‖ = log c`). -/
def frrR08DetDegree (b0 : Basis (Fin n0) K (K ⊗[𝓞 K] H0)) (c : ℝ) : ℝ :=
  -Real.log ((FractionalIdeal.absNorm (frrR08DetIdeal (frrR08CoordImage b0)) : ℚ) : ℝ) -
    Real.log c

variable [Module.Finite (𝓞 K) H0] (b0 : Basis (Fin n0) K (K ⊗[𝓞 K] H0))
  (b1 : Basis (Fin n1) K (K ⊗[𝓞 K] H1)) {c : ℝ}

/-- The H⁰ lattice with density `c`: `covol = c · N(det H⁰_free) · √|d_K|^{n0}`. -/
theorem frrR08_covolume_coordMap (hc : 0 < c) :
    ZLattice.covolume (E := frrR08MixedPi K n0) (LinearMap.range (frrR08CoordMap b0))
        (ENNReal.ofReal c • frrR08RefHaar K n0) =
      c * (((FractionalIdeal.absNorm (frrR08DetIdeal (frrR08CoordImage b0)) : ℚ) : ℝ) *
        √|(discr K : ℝ)| ^ n0) := by
  have hspan := frrR08CoordImage_span b0
  haveI := frrR08Lattice_discrete _ hspan
  haveI := frrR08Lattice_isZLattice _ hspan
  rw [frrR08CoordMap_range, frrR08_covolume_smul _ _ _ hc,
    frrR08_covolume_eq_absNorm_detIdeal _ hspan]

theorem frrR08_absNorm_detIdeal_pos :
    0 < ((FractionalIdeal.absNorm (frrR08DetIdeal (frrR08CoordImage b0)) : ℚ) : ℝ) := by
  have hspan := frrR08CoordImage_span b0
  haveI := frrR08Lattice_discrete _ hspan
  haveI := frrR08Lattice_isZLattice _ hspan
  have h := ZLattice.covolume_pos (frrR08Lattice (frrR08CoordImage b0)) (frrR08RefHaar K n0)
  rw [frrR08_covolume_eq_absNorm_detIdeal _ hspan] at h
  have hd : 0 < √|(discr K : ℝ)| ^ n0 := pow_pos (Real.sqrt_pos.mpr (abs_pos.mpr
    (Int.cast_ne_zero.mpr (discr_ne_zero K)))) _
  exact pos_of_mul_pos_left h hd.le

/-- **χ' in Arakelov-degree form** (Corollary to Theorem 3, `H¹` torsion):
`χ' = deĝ(det H⁰) + log #H⁰_tors − log #H¹`. -/
theorem frrR08HaarChiExpr_eq_detDegree (hT1 : Module.IsTorsion (𝓞 K) H1) (hc : 0 < c) :
    frrR08HaarChiExpr b0 b1 c = frrR08DetDegree b0 c +
      Real.log (Nat.card (Submodule.torsion (𝓞 K) H0)) - Real.log (Nat.card H1) := by
  obtain rfl := frrR08_rank_eq_zero_of_isTorsion b1 hT1
  haveI := frrR08_torsion_finite (K := K) H0
  have ht0 : (0 : ℝ) < Nat.card (Submodule.torsion (𝓞 K) H0) := by exact_mod_cast Nat.card_pos
  have hN := frrR08_absNorm_detIdeal_pos b0
  have hd : 0 < √|(discr K : ℝ)| := Real.sqrt_pos.mpr (abs_pos.mpr
    (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  rw [frrR08HaarChiExpr, frrR08_covolume_coordMap b0 hc, frrR08_covolume_rank_zero,
    frrR08_card_torsion_of_isTorsion hT1, frrR08BaseCovolume_eq, frrR08DetDegree,
    Real.log_div (by positivity) ht0.ne', Real.log_mul hc.ne' (by positivity),
    Real.log_mul hN.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

/-- **X01 for the H⁰ lattice** (FRR's `covolume_eq` shape, with the actual `#H⁰_tors`):
`covol(H⁰, c·2^{r₂ n0}vol) = #H⁰_tors · exp(−χ' − log #H¹ + n0 · log covol O_K)`. -/
theorem frrR08_covolume_eq_exp_haarChiExpr (hT1 : Module.IsTorsion (𝓞 K) H1) (hc : 0 < c) :
    ZLattice.covolume (E := frrR08MixedPi K n0) (LinearMap.range (frrR08CoordMap b0))
        (ENNReal.ofReal c • frrR08RefHaar K n0) =
      (Nat.card (Submodule.torsion (𝓞 K) H0) : ℝ) *
        Real.exp (-frrR08HaarChiExpr b0 b1 c - Real.log (Nat.card H1) +
          n0 * Real.log (frrR08BaseCovolume K)) := by
  haveI := frrR08_torsion_finite (K := K) H0
  have ht0 : (0 : ℝ) < Nat.card (Submodule.torsion (𝓞 K) H0) := by exact_mod_cast Nat.card_pos
  have hN := frrR08_absNorm_detIdeal_pos b0
  have hd : 0 < √|(discr K : ℝ)| := Real.sqrt_pos.mpr (abs_pos.mpr
    (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hcov := frrR08_covolume_coordMap b0 hc
  have hpos : 0 < c * (((FractionalIdeal.absNorm (frrR08DetIdeal (frrR08CoordImage b0)) : ℚ) : ℝ) *
      √|(discr K : ℝ)| ^ n0) := by positivity
  rw [frrR08HaarChiExpr_eq_detDegree b0 b1 hT1 hc, frrR08DetDegree, frrR08BaseCovolume_eq, hcov]
  have : -(-Real.log ((FractionalIdeal.absNorm (frrR08DetIdeal (frrR08CoordImage b0)) : ℚ) : ℝ) -
        Real.log c + Real.log (Nat.card (Submodule.torsion (𝓞 K) H0)) -
        Real.log (Nat.card H1)) - Real.log (Nat.card H1) + n0 * Real.log √|(discr K : ℝ)| =
      Real.log (c * (((FractionalIdeal.absNorm (frrR08DetIdeal (frrR08CoordImage b0)) : ℚ) : ℝ) *
        √|(discr K : ℝ)| ^ n0)) - Real.log (Nat.card (Submodule.torsion (𝓞 K) H0)) := by
    rw [Real.log_mul hc.ne' (by positivity), Real.log_mul hN.ne' (by positivity), Real.log_pow]
    ring
  rw [this, Real.exp_sub, Real.exp_log hpos, Real.exp_log ht0]
  field_simp

end ArithCoh.Deligne.FRR
