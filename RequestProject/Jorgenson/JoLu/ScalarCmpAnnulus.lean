module

public import RequestProject.Jorgenson.JoLu.ScalarCmpFrame

/-!
# R3e on `C⊥`, part 2: the twist-`0` annulus against the half-cylinder, off the constants

The scalar (twist `0`) analogue of `Convergence.traceNorm_annulusDtNOp_sub_halfCyl_le_decay`.
For twist `0` the mode `n = 0` has `κ₀ = √(4μ) → 0` as `μ → 0`, and the annulus block is not
close to the half-cylinder block there (the difference is of order `1/L`, uniformly only for
`μ` bounded below). On `C⊥` (`Q = 1 − proj constFrame`, `ScalarCmpFrame`) this block is removed
and every remaining mode has `κₙ = √(n² + 4μ) ≥ |n| ≥ 1`:

* `scalarModeTerm L μ n = κₙ e^{−κₙ L}` for `n ≠ 0` (`0` for `n = 0`);
* **`scalarMode_sum_le_decay`**: for `L ≥ 4`,
  `Σ_{n ≠ 0} κₙ e^{−κₙ L} ≤ 4 (1 + √(4μ)) e^{−L/4} e^{−√(4μ) L/2}` (the NS bound, by comparison
  `κₙ ≥ κ^{NS}_{|n|−1}`);
* `abs_halfCylEntry_le'`: the half-cylinder blocks are bounded for every twist;
* **`traceNorm_compress_annulus_sub_halfCyl_le_decay`**: for `μ > 0`, `L ≥ 4`,
  `‖Q (annulusDtNOp 0 μ L − modeBlockOp (halfCylEntry 0 μ)) Q‖₁ ≤
    16 (1 + √(4μ)) e^{−L/4} e^{−√(4μ) L/2}`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCmp

/-! ### The scalar mode sum -/

/-- The scalar mode function `n ↦ κₙ e^{−κₙ L}` off the constants (`κₙ = √(n² + 4μ)`). -/
def scalarModeTerm (L μ : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 0 else collarKappa (n : ℝ) μ * Real.exp (-collarKappa (n : ℝ) μ * L)

theorem scalarModeTerm_nonneg (L μ : ℝ) (n : ℤ) : 0 ≤ scalarModeTerm L μ n := by
  unfold scalarModeTerm
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

/-- `κ_{k+1} ≥ κ^{NS}_k`: `√((k+1)² + 4μ) ≥ √((k+½)² + 4μ)`. -/
theorem nsKappa_le_collarKappa_succ (k : ℕ) (μ : ℝ) :
    nsKappa (k : ℤ) (4 * μ) ≤ collarKappa ((k : ℝ) + 1) μ := by
  unfold nsKappa collarKappa
  refine Real.sqrt_le_sqrt ?_
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast
  nlinarith

/-- Per-mode bound for `n = k + 1` and `n = −(k + 1)`. -/
theorem scalarMode_le_decay (k : ℕ) {L μ : ℝ} (hL : 4 ≤ L) (hμ : 0 ≤ μ) :
    collarKappa ((k : ℝ) + 1) μ * Real.exp (-collarKappa ((k : ℝ) + 1) μ * L) ≤
      (1 + Real.sqrt (4 * μ)) * Real.exp (-(L / 4)) *
        Real.exp (-(Real.sqrt (4 * μ) * L / 2)) * Real.exp (-1) ^ k := by
  have h4 : (0 : ℝ) ≤ 4 * μ := by positivity
  have hm := half_le_nsKappa (k : ℤ) h4
  have hm0 : 0 < nsKappa (k : ℤ) (4 * μ) := by linarith
  have h1 := mul_exp_neg_le_of_le (L := L) hm0 (by nlinarith)
    (nsKappa_le_collarKappa_succ k μ)
  exact h1.trans (nsMode_le_decay k hL h4)

theorem collarKappa_neg (ν μ : ℝ) : collarKappa (-ν) μ = collarKappa ν μ := by
  unfold collarKappa; rw [neg_sq]

/-- **The scalar mode sum off the constants, with decay in `μ`**: for `L ≥ 4`,
`Σ_{n ≠ 0} κₙ e^{−κₙ L} ≤ 4 (1 + √(4μ)) e^{−L/4} e^{−√(4μ) L/2}`. -/
theorem scalarMode_sum_le_decay {L μ : ℝ} (hL : 4 ≤ L) (hμ : 0 ≤ μ) :
    Summable (scalarModeTerm L μ) ∧ ∑' n, scalarModeTerm L μ n ≤
      4 * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(L / 4)) *
        Real.exp (-(Real.sqrt (4 * μ) * L / 2))) := by
  set c := (1 + Real.sqrt (4 * μ)) * Real.exp (-(L / 4)) *
    Real.exp (-(Real.sqrt (4 * μ) * L / 2)) with hcdef
  set q := Real.exp (-1)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q ≤ 1 / 2 := exp_neg_one_le_half
  have hc : 0 ≤ c := by have := Real.sqrt_nonneg (4 * μ); positivity
  have h0 := scalarModeTerm_nonneg L μ
  have hpos : ∀ k : ℕ, scalarModeTerm L μ ((k + 1 : ℕ) : ℤ) ≤ c * q ^ k := by
    intro k
    have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [scalarModeTerm, if_neg hne]
    have e : (((k + 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [e]
    exact scalarMode_le_decay k hL hμ
  have hneg : ∀ k : ℕ, scalarModeTerm L μ (-((k : ℤ) + 1)) ≤ c * q ^ k := by
    intro k
    have hne : -((k : ℤ) + 1) ≠ 0 := by omega
    rw [scalarModeTerm, if_neg hne]
    have e : ((-((k : ℤ) + 1) : ℤ) : ℝ) = -((k : ℝ) + 1) := by push_cast; ring
    rw [e, collarKappa_neg]
    exact scalarMode_le_decay k hL hμ
  have hgeo : Summable (fun n : ℕ => c * q ^ n) :=
    (summable_geometric_of_lt_one hq0 (by linarith)).mul_left c
  have hsum : ∑' n : ℕ, c * q ^ n ≤ 2 * c := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith)]
    have : (1 - q)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  have hs1' : Summable (fun k : ℕ => scalarModeTerm L μ ((k + 1 : ℕ) : ℤ)) :=
    Summable.of_nonneg_of_le (fun _ => h0 _) hpos hgeo
  have hs1 : Summable (fun n : ℕ => scalarModeTerm L μ n) :=
    (summable_nat_add_iff 1).1 hs1'
  have hs2 : Summable (fun n : ℕ => scalarModeTerm L μ (-((n : ℤ) + 1))) :=
    Summable.of_nonneg_of_le (fun _ => h0 _) hneg hgeo
  refine ⟨Summable.of_nat_of_neg_add_one hs1 hs2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hs1 hs2, hs1.tsum_eq_zero_add]
  have hz : scalarModeTerm L μ ((0 : ℕ) : ℤ) = 0 := by simp [scalarModeTerm]
  rw [hz, zero_add]
  have t1 := Summable.tsum_le_tsum hpos hs1' hgeo
  have t2 := Summable.tsum_le_tsum hneg hs2 hgeo
  linarith

/-! ### The half-cylinder blocks -/

/-- The half-cylinder blocks are bounded for every twist: `|·| ≤ (2 + √(4μ))/4`. -/
theorem abs_halfCylEntry_le' (τ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (i j : Fin 2) (n : ℤ) :
    |halfCylEntry τ μ i j n| ≤ (2 + Real.sqrt (4 * μ)) / 4 := by
  set ν : ℝ := (n : ℝ) + τ
  have hw := traceWeight_pos ν
  have hw1 : 1 ≤ traceWeight ν := le_max_left _ _
  have hwν : |ν| ≤ traceWeight ν := le_max_right _ _
  have hk := collarKappa_le_abs_add ν hμ
  have hk0 : 0 ≤ collarKappa ν μ := Real.sqrt_nonneg _
  have h1 := abs_one_matrix_le i j
  have hT := abs_twistDiag_le i j
  have e : halfCylEntry τ μ i j n =
      (1 / 4 * collarKappa ν μ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
        ν / 4 * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j) / traceWeight ν := by
    simp only [halfCylEntry, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ν]
    ring
  rw [e, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have hs := Real.sqrt_nonneg (4 * μ)
  have ha : |1 / 4 * collarKappa ν μ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤
      1 / 4 * collarKappa ν μ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4 * collarKappa ν μ)]
    exact mul_le_of_le_one_right (by positivity) h1
  have hb : |ν / 4 * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ |ν| / 4 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_of_le_one_right (by positivity) hT
  have := abs_add_le (1 / 4 * collarKappa ν μ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    (ν / 4 * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j)
  nlinarith [abs_nonneg ν]

/-! ### The compressed annulus bound -/

/-- Per-mode entry bound for twist `0` off the constants. -/
theorem sum_abs_perp_annulus_sub_halfCyl_le {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 1 ≤ L) (n : ℤ) :
    ∑ i, ∑ j, |perpEntry (fun i j => annulusOpEntry 0 μ L i j - halfCylEntry 0 μ i j) i j n| ≤
      2 * scalarModeTerm L μ n := by
  by_cases hn : n = 0
  · simp [perpEntry, hn, scalarModeTerm]
  · simp only [perpEntry, if_neg hn, Pi.sub_apply]
    rw [scalarModeTerm, if_neg hn]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    have hκn : |(n : ℝ)| ≤ collarKappa (n : ℝ) μ := by
      rw [collarKappa, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hκ : 0 < collarKappa (n : ℝ) μ := by linarith
    have hκL : 1 ≤ collarKappa (n : ℝ) μ * L := by nlinarith
    have hN := norm_annulusDtN_sub_le hκ hκL
    have hw : 1 ≤ traceWeight (n : ℝ) := le_max_left _ _
    have hpt : ∀ i j, |annulusOpEntry 0 μ L i j n - halfCylEntry 0 μ i j n| ≤
        (1 / 4) * |(annulusDtN (collarKappa (n : ℝ) μ) L -
          collarKappa (n : ℝ) μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| := by
      intro i j
      rw [annulusOpEntry_sub_halfCylEntry, add_zero, abs_div,
        abs_of_pos (by linarith : (0 : ℝ) < traceWeight (n : ℝ)), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact div_le_self (by positivity) hw
    calc ∑ i, ∑ j, |annulusOpEntry 0 μ L i j n - halfCylEntry 0 μ i j n|
        ≤ ∑ i, ∑ j, (1 / 4) * |(annulusDtN (collarKappa (n : ℝ) μ) L -
            collarKappa (n : ℝ) μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = (1 / 4) * ∑ i, ∑ j, |(annulusDtN (collarKappa (n : ℝ) μ) L -
            collarKappa (n : ℝ) μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| := by
          simp only [Finset.mul_sum]
      _ ≤ (1 / 4) * (8 * collarKappa (n : ℝ) μ * Real.exp (-collarKappa (n : ℝ) μ * L)) :=
          mul_le_mul_of_nonneg_left hN (by norm_num)
      _ = 2 * (collarKappa (n : ℝ) μ * Real.exp (-collarKappa (n : ℝ) μ * L)) := by ring

theorem summable_perp_annulus_sub_halfCyl {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 4 ≤ L) (i j : Fin 2) :
    Summable fun n =>
      |perpEntry (fun i j => annulusOpEntry 0 μ L i j - halfCylEntry 0 μ i j) i j n| := by
  have hs := (scalarMode_sum_le_decay hL hμ).1
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (hs.mul_left 2)
  refine le_trans ?_ (sum_abs_perp_annulus_sub_halfCyl_le hμ (by linarith) n)
  set f := fun i j => |perpEntry (fun i j => annulusOpEntry 0 μ L i j - halfCylEntry 0 μ i j)
    i j n|
  have h1 : f i j ≤ ∑ j', f i j' :=
    Finset.single_le_sum (f := fun j' => f i j') (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', f i j' ≤ ∑ i', ∑ j', f i' j' :=
    Finset.single_le_sum (f := fun i' => ∑ j', f i' j')
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

/-- **The twist-`0` annulus DtN against the half-cylinder on `C⊥`**: for `μ > 0`, `L ≥ 4`,
`‖Q (annulusDtNOp 0 μ L − modeBlockOp (halfCylEntry 0 μ)) Q‖₁ ≤
  16 (1 + √(4μ)) e^{−L/4} e^{−√(4μ) L/2}`. -/
theorem traceNorm_compress_annulus_sub_halfCyl_le_decay {μ L : ℝ} (hμ : 0 < μ) (hL : 4 ≤ L) :
    IsNuclear ((1 - proj constFrame) *
        (annulusDtNOp 0 μ L - modeBlockOp (halfCylEntry 0 μ)) * (1 - proj constFrame)) ∧
      traceNorm ((1 - proj constFrame) *
        (annulusDtNOp 0 μ L - modeBlockOp (halfCylEntry 0 μ)) * (1 - proj constFrame)) ≤
      16 * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(L / 4)) *
        Real.exp (-(Real.sqrt (4 * μ) * L / 2))) := by
  have hL0 : 0 < L := by linarith
  set C := annulusOpBound μ L + (2 + Real.sqrt (4 * μ)) / 4
  have hA := fun i j n => abs_annulusOpEntry_le 0 hμ hL0 i j n
  have hH := fun i j n => abs_halfCylEntry_le' 0 hμ.le i j n
  have hD : ∀ i j n, |(fun i j => annulusOpEntry 0 μ L i j - halfCylEntry 0 μ i j) i j n| ≤ C := by
    intro i j n
    exact (abs_sub _ _).trans (add_le_add (hA i j n) (hH i j n))
  have e : annulusDtNOp 0 μ L - modeBlockOp (halfCylEntry 0 μ) =
      modeBlockOp (fun i j => annulusOpEntry 0 μ L i j - halfCylEntry 0 μ i j) := by
    ext φ : 1
    refine two_ext (fun n => ?_) (fun n => ?_)
    · rw [ContinuousLinearMap.sub_apply, fst_sub, down_sub, annulusDtNOp_eq_modeBlockOp,
        modeBlockOp_fst_coeff hA, modeBlockOp_fst_coeff hH, modeBlockOp_fst_coeff hD]
      simp only [Pi.sub_apply]; push_cast; ring
    · rw [ContinuousLinearMap.sub_apply, snd_sub, down_sub, annulusDtNOp_eq_modeBlockOp,
        modeBlockOp_snd_coeff hA, modeBlockOp_snd_coeff hH, modeBlockOp_snd_coeff hD]
      simp only [Pi.sub_apply]; push_cast; ring
  rw [e]
  obtain ⟨hN, hT⟩ := traceNorm_compress_modeBlockOp_le hD
    (summable_perp_annulus_sub_halfCyl hμ.le hL)
  refine ⟨hN, hT.trans ?_⟩
  obtain ⟨hs, hsum⟩ := scalarMode_sum_le_decay hL hμ.le
  have hsumij := summable_perp_annulus_sub_halfCyl hμ.le hL
  have e2 : ∑ i, ∑ j, ∑' n,
      |perpEntry (fun i j => annulusOpEntry 0 μ L i j - halfCylEntry 0 μ i j) i j n| =
      ∑' n, ∑ i, ∑ j,
        |perpEntry (fun i j => annulusOpEntry 0 μ L i j - halfCylEntry 0 μ i j) i j n| := by
    rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hsumij i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum (fun j _ => hsumij i j)]
  have h3 : ∑' n, ∑ i, ∑ j,
      |perpEntry (fun i j => annulusOpEntry 0 μ L i j - halfCylEntry 0 μ i j) i j n| ≤
      ∑' n, 2 * scalarModeTerm L μ n :=
    Summable.tsum_le_tsum (fun n => sum_abs_perp_annulus_sub_halfCyl_le hμ.le (by linarith) n)
      (summable_sum fun i _ => summable_sum fun j _ => hsumij i j) (hs.mul_left 2)
  rw [e2]
  rw [tsum_mul_left] at h3
  nlinarith

end ArithCoh.Jorgenson.JoLu.ScalarCmp
