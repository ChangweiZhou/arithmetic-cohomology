import RequestProject.Parshin.Petri_branch.Plucker
import RequestProject.Parshin.CompactPlucker.NonCollapse
import RequestProject.Parshin.CorrelatedWedge.Normalization

/-!
# All-function minors versus increasing-subset minors

`Petri_branch.fullMinorMass` sums `|det|²` over *all* row selections
`Fin r → Fin m`; `CompactPlucker.packetMass` sums over increasing subsets.
`CorrelatedWedge.ordered_constant_of_mass_conversion` was conditional on the
comparison between the two.  Here it is proved: the all-function mass is
exactly `r!` times the subset mass, so the factorial-normalized constant
`√5/5184` holds for the repository's actual packet without premises.

The proof is an all-function Cauchy--Binet identity
`∑_j det(A_{·j}) det(B_{j·}) = r! · det(AB)`, valid over any commutative ring.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace ArithCoh.Parshin.LooseEnds

variable {R : Type*} [CommRing R] {r m : ℕ}

/-- Column expansion of a product determinant over all functions. -/
theorem det_mul_eq_sum_fun (A : Matrix (Fin r) (Fin m) R) (B : Matrix (Fin m) (Fin r) R) :
    (A * B).det = ∑ k : Fin r → Fin m, (∏ i, B (k i) i) * (A.submatrix id k).det := by
  simp only [Matrix.det_apply, Matrix.mul_apply, Matrix.submatrix_apply, id]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_smul_comm, mul_comm]

/-- All-function Cauchy--Binet: each subset is counted `r!` times. -/
theorem sum_fun_minors (A : Matrix (Fin r) (Fin m) R) (B : Matrix (Fin m) (Fin r) R) :
    ∑ j : Fin r → Fin m, (A.submatrix id j).det * (B.submatrix j id).det =
      (Nat.factorial r : R) * (A * B).det := by
  simp_rw [Matrix.det_apply (B.submatrix _ id), Finset.mul_sum]
  rw [Finset.sum_comm]
  have hσ : ∀ σ : Equiv.Perm (Fin r),
      ∑ j : Fin r → Fin m, (A.submatrix id j).det *
          (Equiv.Perm.sign σ • ∏ i, B.submatrix j id (σ i) i) =
        ∑ k : Fin r → Fin m, (∏ i, B (k i) i) * (A.submatrix id k).det := by
    intro σ
    rw [← (Equiv.arrowCongr σ (Equiv.refl (Fin m))).sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : A.submatrix id (Equiv.arrowCongr σ (Equiv.refl (Fin m)) k) =
        (A.submatrix id k).submatrix id σ.symm := by
      ext i l; simp [Equiv.arrowCongr_apply]
    rw [hsub, Matrix.det_permute', Equiv.Perm.sign_symm]
    simp only [Matrix.submatrix_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
      Function.comp_apply, id, Equiv.symm_apply_apply]
    have hs : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    rw [Units.smul_def, zsmul_eq_mul]
    linear_combination ((A.submatrix id k).det * ∏ x, B (k x) x) * hs
  rw [Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, det_mul_eq_sum_fun]

/-- The all-function minor mass is exactly `r!` times the subset mass. -/
theorem fullMinorMass_eq_factorial_mul_packetMass (E : Matrix (Fin m) (Fin r) ℂ) :
    Petri_branch.fullMinorMass E = (Nat.factorial r : ℝ) * CompactPlucker.packetMass E := by
  have key := sum_fun_minors E.transpose E.transpose.conjTranspose
  have hterm : ∀ j : Fin r → Fin m,
      (E.transpose.submatrix id j).det * (E.transpose.conjTranspose.submatrix j id).det =
        ((‖Petri_branch.rowMinor E j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    have h1 : E.transpose.submatrix id j = (E.submatrix j id).transpose := rfl
    have h2 : E.transpose.conjTranspose.submatrix j id =
        (E.submatrix j id).transpose.conjTranspose := rfl
    rw [h1, h2, Matrix.det_conjTranspose, Matrix.det_transpose]
    simpa only [Complex.ofReal_pow, Petri_branch.rowMinor] using
      Complex.mul_conj' ((E.submatrix j id).det)
  simp_rw [hterm] at key
  have hre := congrArg Complex.re key
  rw [Complex.re_sum] at hre
  simp only [Complex.ofReal_re] at hre
  unfold Petri_branch.fullMinorMass CompactPlucker.packetMass
  rw [hre, ← Envelope.real_gram_determinant]
  simp [Complex.mul_re]

/-- Norm form: the all-function Plücker norm is the factorial-normalized packet norm. -/
theorem fullPluckerNorm_eq_factorialNormalized (E : Matrix (Fin m) (Fin r) ℂ) :
    Petri_branch.fullPluckerNorm E =
      CorrelatedWedge.factorialNormalized r (CompactPlucker.packetNorm E) := by
  unfold Petri_branch.fullPluckerNorm CorrelatedWedge.factorialNormalized
    CompactPlucker.packetNorm
  rw [fullMinorMass_eq_factorial_mul_packetMass, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- The previously conditional normalization bridge, now unconditional: the
subset ratio `1/1728` yields `√5/5184` for the all-function packet. -/
theorem ordered_constant {m : ℕ} (A : Matrix (Fin m) (Fin 3) ℂ) (B : Matrix (Fin m) (Fin 6) ℂ)
    (hq : CompactPlucker.packetNorm B / (CompactPlucker.packetNorm A) ^ 4 = 1 / 1728) :
    Petri_branch.fullPluckerNorm B / (Petri_branch.fullPluckerNorm A) ^ 4 =
      Real.sqrt 5 / 5184 := by
  rw [fullPluckerNorm_eq_factorialNormalized, fullPluckerNorm_eq_factorialNormalized,
    CorrelatedWedge.factorial_ratio, hq]
  exact CorrelatedWedge.factorial_constant

end ArithCoh.Parshin.LooseEnds
