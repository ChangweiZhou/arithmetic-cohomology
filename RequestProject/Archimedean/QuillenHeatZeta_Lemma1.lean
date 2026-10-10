module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma 1: variational port, basic definitions
Rayleigh sphere/values, principal eigenvalue; basic comparison lemmas.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section VariationalPort

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  (emb : V →L[ℝ] L) {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- The unit sphere of `L` pulled back along `emb`. -/
def qzRayleighSphere : Set V :=
  {U | ‖emb U‖ = 1}

/-- The values a bilinear form takes on the `emb`-unit sphere. -/
def qzRayleighValues (B : V →L[ℝ] V →L[ℝ] ℝ) : Set ℝ :=
  (fun U => B U U) '' qzRayleighSphere emb

/-- Principal eigenvalue: infimum of the Rayleigh quotient. -/
def qzPrincipalEigenvalue (B : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  sInf (qzRayleighValues emb B)

/-- The values on the `emb`-unit sphere inside a constraint set `S`. -/
def qzRayleighValuesOn (B : V →L[ℝ] V →L[ℝ] ℝ) (S : Set V) : Set ℝ :=
  (fun U => B U U) '' (qzRayleighSphere emb ∩ S)

/-- The constrained infimum (later eigenvalues). -/
def qzEigenvalueOn (B : V →L[ℝ] V →L[ℝ] ℝ) (S : Set V) : ℝ :=
  sInf (qzRayleighValuesOn emb B S)

omit [CompleteSpace V] [CompleteSpace L] in
/-- A coercive form is positive semidefinite
(from `DirectMethodForm.lean`). -/
lemma qz_bilin_self_nonneg (hco : IsCoercive B) (U : V) : 0 ≤ B U U := by
  obtain ⟨C, hC, hcoer⟩ := hco
  nlinarith [hcoer U, mul_nonneg (mul_nonneg hC.le (norm_nonneg U)) (norm_nonneg U)]

omit [CompleteSpace V] [CompleteSpace L] in
/-- The constraint set is inhabited when some element has nonzero image. -/
lemma qz_rayleighSphere_nonempty (hne : ∃ W : V, emb W ≠ 0) :
    (qzRayleighSphere emb).Nonempty := by
  obtain ⟨W, hV⟩ := hne
  have hpos : 0 < ‖emb W‖ := norm_pos_iff.mpr hV
  refine ⟨‖emb W‖⁻¹ • W, ?_⟩
  show ‖emb (‖emb W‖⁻¹ • W)‖ = 1
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

omit [CompleteSpace V] [CompleteSpace L] in
/-- Positive semidefiniteness bounds the Rayleigh values below. -/
lemma qz_rayleighValues_bddBelow (hco : IsCoercive B) :
    BddBelow (qzRayleighValues emb B) :=
  ⟨0, by rintro _ ⟨U, -, rfl⟩; exact qz_bilin_self_nonneg hco U⟩

omit [CompleteSpace V] [CompleteSpace L] in
/-- The infimum is a lower bound on the constraint set. -/
lemma qz_principalEigenvalue_le (hco : IsCoercive B) {U : V} (hU : ‖emb U‖ = 1) :
    qzPrincipalEigenvalue emb B ≤ B U U :=
  csInf_le (qz_rayleighValues_bddBelow emb hco) ⟨U, hU, rfl⟩

omit [CompleteSpace V] [CompleteSpace L] in
/-- Rayleigh bound off the constraint set: `λ₁‖U‖² ≤ B[U,U]`. -/
theorem qz_principalEigenvalue_mul_norm_sq_le (hco : IsCoercive B) (U : V) :
    qzPrincipalEigenvalue emb B * ‖emb U‖ ^ 2 ≤ B U U := by
  rcases eq_or_ne (emb U) 0 with h0 | h0
  · rw [h0]
    simpa using qz_bilin_self_nonneg hco U
  · have hpos : 0 < ‖emb U‖ := norm_pos_iff.mpr h0
    have hsphere : ‖emb (‖emb U‖⁻¹ • U)‖ = 1 := by
      simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_mul_cancel₀ hpos.ne'
    have hval : B (‖emb U‖⁻¹ • U) (‖emb U‖⁻¹ • U)
        = ‖emb U‖⁻¹ * (‖emb U‖⁻¹ * B U U) := by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hle := qz_principalEigenvalue_le emb hco hsphere
    rw [hval] at hle
    have hs2 : (0 : ℝ) < ‖emb U‖ ^ 2 := by positivity
    calc qzPrincipalEigenvalue emb B * ‖emb U‖ ^ 2
        ≤ ‖emb U‖⁻¹ * (‖emb U‖⁻¹ * B U U) * ‖emb U‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle hs2.le
      _ = B U U := by field_simp

omit [CompleteSpace V] [CompleteSpace L] in
/-- Coercivity bounds the principal eigenvalue below. -/
lemma qz_le_principalEigenvalue_of_coercive (hne : ∃ W : V, emb W ≠ 0) {C : ℝ} (hC : 0 < C)
    (hcoer : ∀ U : V, C * ‖U‖ * ‖U‖ ≤ B U U) :
    C / ‖emb‖ ^ 2 ≤ qzPrincipalEigenvalue emb B := by
  obtain ⟨W, hW⟩ := hne
  have hE : 0 < ‖emb‖ := norm_pos_iff.mpr fun h => hW (by simp [h])
  refine le_csInf ((qz_rayleighSphere_nonempty emb ⟨W, hW⟩).image _) ?_
  rintro _ ⟨U, hU, rfl⟩
  change C / ‖emb‖ ^ 2 ≤ B U U
  have h1 : (1 : ℝ) ≤ ‖emb‖ * ‖U‖ := hU ▸ emb.le_opNorm U
  have h2 : 1 ≤ (‖emb‖ * ‖U‖) * (‖emb‖ * ‖U‖) := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hcoer U, mul_le_mul_of_nonneg_left h2 hC.le]

omit [CompleteSpace V] [CompleteSpace L] in
/-- The principal eigenvalue of a coercive form is positive. -/
theorem qz_principalEigenvalue_pos (hco : IsCoercive B) (hne : ∃ W : V, emb W ≠ 0) :
    0 < qzPrincipalEigenvalue emb B := by
  obtain ⟨C, hC, hcoer⟩ := id hco
  obtain ⟨W, hW⟩ := hne
  have hE : 0 < ‖emb‖ := norm_pos_iff.mpr fun h => hW (by simp [h])
  exact lt_of_lt_of_le (by positivity)
    (qz_le_principalEigenvalue_of_coercive emb ⟨W, hW⟩ hC hcoer)

end VariationalPort

end ArithCoh.Archimedean