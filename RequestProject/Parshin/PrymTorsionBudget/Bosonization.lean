import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymTorsionBudget

/-- Half-log spectral torsions in the normalized 63-root comparison.
The arguments are numbers; this does not construct Dolbeault operators. -/
def spectralCombination (logT₂ : ℝ) (logT : Fin 63 → ℝ) : ℝ :=
  -(logT₂ / 2) + (2 / 21) * ∑ η, logT η / 2

/-- Partition ratio in the theta convention used by the input bosonization.
Positivity of all partition functions is required by the logarithm lemmas. -/
def partitionRatio (Z₂ : ℝ) (Z : Fin 63 → ℝ) : ℝ :=
  (∏ η, Z η) ^ (2 / 21 : ℝ) / Z₂

theorem partitionRatio_pos (Z₂ : ℝ) (Z : Fin 63 → ℝ)
    (h₂ : 0 < Z₂) (hZ : ∀ η, 0 < Z η) :
    0 < partitionRatio Z₂ Z := by
  exact div_pos (Real.rpow_pos_of_pos (Finset.prod_pos fun η _ => hZ η) _) h₂

theorem log_partitionRatio (Z₂ : ℝ) (Z : Fin 63 → ℝ)
    (h₂ : 0 < Z₂) (hZ : ∀ η, 0 < Z η) :
    Real.log (partitionRatio Z₂ Z) =
      (2 / 21) * ∑ η, Real.log (Z η) - Real.log Z₂ := by
  rw [partitionRatio, Real.log_div
    (ne_of_gt (Real.rpow_pos_of_pos (Finset.prod_pos fun η _ => hZ η) _)) h₂.ne',
    Real.log_rpow (Finset.prod_pos fun η _ => hZ η),
    Real.log_prod (fun η _ => (hZ η).ne')]

/-- The period factor is retained explicitly. This definition also avoids
silently identifying the Gaussian theta norm with its Petersson normalization. -/
def normalizedPartitionRatio (P Z₂ : ℝ) (Z : Fin 63 → ℝ) : ℝ :=
  Real.exp ((5 / 2) * P) * partitionRatio Z₂ Z

theorem normalizedPartitionRatio_pos (P Z₂ : ℝ) (Z : Fin 63 → ℝ)
    (h₂ : 0 < Z₂) (hZ : ∀ η, 0 < Z η) :
    0 < normalizedPartitionRatio P Z₂ Z := by
  exact mul_pos (Real.exp_pos _) (partitionRatio_pos Z₂ Z h₂ hZ)

theorem log_normalizedPartitionRatio (P Z₂ : ℝ) (Z : Fin 63 → ℝ)
    (h₂ : 0 < Z₂) (hZ : ∀ η, 0 < Z η) :
    Real.log (normalizedPartitionRatio P Z₂ Z) =
      (5 / 2) * P + Real.log (partitionRatio Z₂ Z) := by
  rw [normalizedPartitionRatio, Real.log_mul (Real.exp_ne_zero _)
    (partitionRatio_pos Z₂ Z h₂ hZ).ne', Real.log_exp]

/-- Consumer of the individual integrated bosonization identities. The
geometric partition integrals, nonspeciality, and integration theorem are
standard analytic inputs, not proved or installed as axioms in this file.
b₄ and b₈ include the respective 2! and 6! denominators. -/
theorem spectral_bosonization (logT₂ b₄ b₈ DAr P Z₂ : ℝ)
    (logT Z : Fin 63 → ℝ) (h₂ : 0 < Z₂) (hZ : ∀ η, 0 < Z η)
    (hT₂ : logT₂ = b₈ - DAr / 2 + P / 2 + Real.log Z₂)
    (hT : ∀ η, logT η = b₄ - DAr / 2 + P / 2 + Real.log (Z η)) :
    spectralCombination logT₂ logT =
      (6 * b₄ - b₈) / 2 - (5 / 4) * DAr +
        Real.log (normalizedPartitionRatio P Z₂ Z) / 2 := by
  have hsum : (∑ η, logT η / 2) =
      (63 : ℝ) * (b₄ - DAr / 2 + P / 2) / 2 +
        (∑ η, Real.log (Z η)) / 2 := by
    simp_rw [hT]
    simp only [add_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_div]
    ring
  rw [spectralCombination, hsum, hT₂,
    log_normalizedPartitionRatio P Z₂ Z h₂ hZ,
    log_partitionRatio Z₂ Z h₂ hZ]
  ring

/-- Substitution of the standard scalar delta normalization. In particular,
the scalar anomaly survives with coefficient 5/24, rather than cancelling. -/
theorem spectral_delta_converter (rho b₄ b₈ DAr c₃ delta Q : ℝ)
    (hρ : rho = (6 * b₄ - b₈) / 2 - (5 / 4) * DAr + Real.log Q / 2)
    (hδ : delta = c₃ - 6 * DAr) :
    rho = (6 * b₄ - b₈) / 2 - (5 / 24) * c₃ +
      (5 / 24) * delta + Real.log Q / 2 := by
  linear_combination hρ - (5 / 24) * hδ

/-- The 2! and 6! integration constants are kept in logarithmic form.
The individual b inputs must use the same Dolbeault normalization. -/
theorem genus_three_partition_constant (b₄ b₈ logTwoPi c₃ : ℝ)
    (h₄ : b₄ = 2 * logTwoPi + c₃ / 4 - Real.log 2)
    (h₈ : b₈ = -2 * logTwoPi + c₃ / 4 - Real.log 720) :
    (6 * b₄ - b₈) / 2 = 7 * logTwoPi + (5 / 8) * c₃ -
      3 * Real.log 2 + Real.log 720 / 2 := by
  rw [h₄, h₈]
  ring

/-- Once the scalar determinant is bounded above, the missing analytic
estimate is a lower bound for the actual normalized partition ratio. -/
theorem spectral_lower_bound (rho C DAr U A Q : ℝ) (hQ : 0 < Q)
    (hρ : rho = C - (5 / 4) * DAr + Real.log Q / 2)
    (hD : DAr ≤ U) (hpartition : Real.exp (-A) ≤ Q) :
    C - (5 / 4) * U - A / 2 ≤ rho := by
  have hlog := (Real.log_le_log_iff (Real.exp_pos (-A)) hQ).2 hpartition
  rw [Real.log_exp] at hlog
  linarith

/-- Exact comparison target, with no bound on a raw twisted determinant. -/
theorem spectral_lower_bound_iff (rho C DAr L Q : ℝ) (hQ : 0 < Q)
    (hρ : rho = C - (5 / 4) * DAr + Real.log Q / 2) :
    L ≤ rho ↔ Real.exp (2 * (L - C) + (5 / 2) * DAr) ≤ Q := by
  rw [← Real.log_le_log_iff (Real.exp_pos _) hQ, Real.log_exp]
  constructor <;> intro h <;> linarith

/-- Positive normalized partition data are uniquely determined by the
spectral identity. A different marking must give the same Q if it produces
the same spectral torsions, scalar determinant, and universal constant. -/
theorem partition_ratio_reconstruction (rho C DAr Q : ℝ) (hQ : 0 < Q)
    (hρ : rho = C - (5 / 4) * DAr + Real.log Q / 2) :
    Q = Real.exp (2 * (rho - C) + (5 / 2) * DAr) := by
  have hlog : Real.log Q = 2 * (rho - C) + (5 / 2) * DAr := by linarith
  rw [← hlog, Real.exp_log hQ]

theorem partition_ratio_unique (rho C DAr Q Q' : ℝ) (hQ : 0 < Q) (hQ' : 0 < Q')
    (h : rho = C - (5 / 4) * DAr + Real.log Q / 2)
    (h' : rho = C - (5 / 4) * DAr + Real.log Q' / 2) : Q = Q' := by
  rw [partition_ratio_reconstruction rho C DAr Q hQ h,
    partition_ratio_reconstruction rho C DAr Q' hQ' h']

/-- If residual area is normalized to probability, the two- and six-point
partition integrals acquire different mass powers. This consumes their
individual measure-scaling identities; it does not identify probability
volume with the canonical measure. -/
theorem probability_partition_mass_converter (A P Z₂ Z₂p : ℝ)
    (Z Zp : Fin 63 → ℝ) (hA : 0 < A) (h₂ : 0 < Z₂) (hZ : ∀ η, 0 < Z η)
    (h₂p : Z₂p = Z₂ / A ^ (6 : ℕ))
    (hp : ∀ η, Zp η = Z η / A ^ (2 : ℕ)) :
    Real.log (normalizedPartitionRatio P Z₂p Zp) =
      Real.log (normalizedPartitionRatio P Z₂ Z) - 6 * Real.log A := by
  have h₂pos : 0 < Z₂p := by rw [h₂p]; positivity
  have hZpos : ∀ η, 0 < Zp η := by intro η; rw [hp]; exact div_pos (hZ η) (pow_pos hA _)
  have hlog₂ : Real.log Z₂p = Real.log Z₂ - 6 * Real.log A := by
    rw [h₂p, Real.log_div h₂.ne' (pow_ne_zero _ hA.ne'), Real.log_pow]
    norm_num
  have hlogZ : ∀ η, Real.log (Zp η) = Real.log (Z η) - 2 * Real.log A := by
    intro η
    rw [hp, Real.log_div (hZ η).ne' (pow_ne_zero _ hA.ne'), Real.log_pow]
    norm_num
  rw [log_normalizedPartitionRatio P Z₂p Zp h₂pos hZpos,
    log_normalizedPartitionRatio P Z₂ Z h₂ hZ,
    log_partitionRatio Z₂p Zp h₂pos hZpos,
    log_partitionRatio Z₂ Z h₂ hZ, hlog₂]
  simp_rw [hlogZ]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The lost mass term is variable in a degeneration; it cannot be
absorbed into a universal genus constant. -/
theorem probability_spectral_mass_converter (rho C DAr logQarea logQprob logA : ℝ)
    (hρ : rho = C - (5 / 4) * DAr + logQarea / 2)
    (hmass : logQprob = logQarea - 6 * logA) :
    rho = C - (5 / 4) * DAr + logQprob / 2 + 3 * logA := by
  linear_combination hρ - hmass / 2

/-- Only a logical countermodel for positive numerical partition data.
It is not a family of curves or a disproof of the desired geometric estimate. -/
theorem positive_partition_data_insufficient (L : ℝ) :
    ∃ Z₂ : ℝ, 0 < Z₂ ∧
      Real.log (normalizedPartitionRatio 0 Z₂ (fun _ => 1)) / 2 < L := by
  refine ⟨Real.exp (2 * (|L| + 1)), Real.exp_pos _, ?_⟩
  rw [log_normalizedPartitionRatio 0 _ _ (Real.exp_pos _) (by intro; norm_num),
    log_partitionRatio _ _ (Real.exp_pos _) (by intro; norm_num)]
  simp only [Real.log_one, Finset.sum_const_zero, Real.log_exp]
  have := neg_abs_le L
  linarith

end ArithCoh.Parshin.PrymTorsionBudget
