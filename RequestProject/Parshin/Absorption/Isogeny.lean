module
public import RequestProject.Parshin.Absorption.Quotients
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Absorption

/-- Morphism-group proof of cross-term vanishing. The torsion-free morphism
space is the standard connected-source/finite-image realization input. -/
theorem cross_term_zero {H : Type*} [AddCommGroup H] [Module ℚ H]
    {cross transported : H} (hnorm : transported = cross) (hchar : transported = -cross) : cross = 0 := by
  have hh : (2:ℚ) • cross = 0 := by rw [two_smul]; have h := hnorm.symm.trans hchar; exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

/-- On rational realizations, norm/pullback, deck-invariance and the distinct
characters prove the entire diagonal [2], rather than assuming that matrix. -/
theorem norm_pullback_diagonal {V C : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup C] [Module ℚ C]
    (pull : Fin 3 → V →ₗ[ℚ] C) (norm : Fin 3 → C →ₗ[ℚ] V) (deck : Fin 3 → C →ₗ[ℚ] C)
    (hdiag : ∀ i x, norm i (pull i x) = 2 • x)
    (hnorm : ∀ i x, norm i (deck i x) = norm i x)
    (hchar : ∀ i j x, i ≠ j → deck i (pull j x) = -pull j x) :
    ∀ (x : Fin 3 → V) i, norm i (∑ j, pull j (x j)) = 2 • x i := by
  intro x i
  have hcross (j : Fin 3) (hji : j ≠ i) : norm i (pull j (x j)) = 0 := by
    apply cross_term_zero (transported := norm i (deck i (pull j (x j))))
    · exact hnorm i _
    · rw [hchar i j (x j) (Ne.symm hji),map_neg]
  rw [map_sum,Finset.sum_eq_single i]
  · exact hdiag i (x i)
  · intro j _ hj; exact hcross j hj
  · simp

/-- Degrees of adjoints agree; composition degree is 2^(2g), with g=3.
Degree eight is deduced from those standard polarization/degree rules. -/
theorem polarized_degree {d da : ℕ} (hadjoint : da = d) (hcompose : d*da = 2^6) : d = 8 ∧ da = 8 := by
  subst da
  have h : d*d = 64 := by norm_num at hcompose; exact hcompose
  constructor <;> nlinarith

theorem isogeny_height_error {h product : ℝ} (hforward : h ≤ product+Real.log 8/2)
    (hadjoint : product ≤ h+Real.log 8/2) : |h-product| ≤ Real.log 8/2 := by
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end ArithCoh.Parshin.Absorption
