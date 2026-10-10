module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma 3: eigenvalue growth → zeta convergence
VariationalEigenData + WeylLowerBound (named); spectral zeta summability
for Re(s)>1 and heat-trace summability PROVED.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section EigenGrowth

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- Variational eigenvalue sequence (named analytic input).
The conclusion of the iterated constrained-minimisation construction
(EllipticPDE `Spectrum/EigenFamily.lean`: `exists_eigen_family`, via
Rellich compactness and the minimiser machinery whose comparison lemmas
are ported in §A): an L²-orthonormal eigenfamily with increasing
eigenvalues diverging to `+∞`. -/
structure VariationalEigenData (emb : V →L[ℝ] L) (B : V →L[ℝ] V →L[ℝ] ℝ) where
  eigfun : ℕ → V
  eigval : ℕ → ℝ
  eigfun_norm : ∀ n, ‖emb (eigfun n)‖ = 1
  eigfun_orth : ∀ m n, m ≠ n → ⟪emb (eigfun m), emb (eigfun n)⟫ = 0
  eig_eq : ∀ n, ∀ W : V, B (eigfun n) W = eigval n * ⟪emb (eigfun n), emb W⟫
  eigval_mono : Monotone eigval
  eigval_tendsto : Tendsto eigval atTop atTop

/-- Weyl-type lower bound (named analytic input): on a closed surface the
positive eigenvalues grow at least linearly. This is the analytic content
of the min-max comparison (Dirichlet bracketing); only the lower bound is
needed for the zeta pole structure. -/
structure WeylLowerBound (D : VariationalEigenData emb B) where
  c : ℝ
  c_pos : 0 < c
  lower : ∀ n : ℕ, c * ((n : ℝ) + 1) ≤ D.eigval (n + 1)

/-- Positive eigenvalues are positive. -/
lemma eigval_pos_of_weyl {D : VariationalEigenData emb B} (W : WeylLowerBound D)
    (n : ℕ) : 0 < D.eigval (n + 1) :=
  lt_of_lt_of_le (mul_pos W.c_pos (by positivity : (0:ℝ) < (n : ℝ) + 1)) (W.lower n)

/-- Spectral-zeta summability (PROVED): from the Weyl lower bound, the
Dirichlet series `Σ λₙ^{-s}` converges for `Re(s) > 1` (surface case),
by comparison with the p-series. This is the convergence half of the
zeta-function pole structure. -/
theorem spectral_zeta_summable {D : VariationalEigenData emb B} (W : WeylLowerBound D)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => ((D.eigval (n + 1) : ℂ)) ^ (-s)) := by
  have h2 : Summable (fun n : ℕ => (((n : ℝ) + 1)) ^ (-s.re)) := by
    have h3 : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) :=
      Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)
    have h4 := Summable.comp_injective h3
      (show Function.Injective (fun n : ℕ => n + 1) from fun a b h => Nat.add_right_cancel h)
    have h5 : (fun n : ℕ => (((n : ℝ) + 1)) ^ (-s.re))
        = ((fun n : ℕ => (n : ℝ) ^ (-s.re)) ∘ (fun n : ℕ => n + 1)) := by
      funext n
      simp [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [h5]; exact h4
  have hdom : Summable (fun n : ℕ => (W.c * ((n : ℝ) + 1)) ^ (-s.re)) := by
    have heq : ∀ n : ℕ, (W.c * ((n : ℝ) + 1)) ^ (-s.re)
        = W.c ^ (-s.re) * ((((n : ℝ) + 1)) ^ (-s.re)) :=
      fun n => Real.mul_rpow W.c_pos.le (by positivity)
    simp_rw [heq]
    exact Summable.mul_left _ h2
  apply Summable.of_norm
  have hnorm : ∀ n : ℕ, ‖((D.eigval (n + 1) : ℂ) ^ (-s))‖
      = (D.eigval (n + 1)) ^ (-s.re) := by
    intro n
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (eigval_pos_of_weyl W n) (-s), Complex.neg_re]
  simp_rw [hnorm]
  have hexp : -s.re ≤ 0 := by linarith
  refine Summable.of_nonneg_of_le
    (fun n => Real.rpow_nonneg (le_of_lt (eigval_pos_of_weyl W n)) _) ?_ hdom
  intro n
  exact Real.rpow_le_rpow_of_nonpos
    (mul_pos W.c_pos (by positivity : (0:ℝ) < (n : ℝ) + 1)) (W.lower n) hexp

/-- Heat-trace summability (PROVED): `Σ e^{-tλₙ}` converges for `t > 0`,
by geometric comparison from the Weyl bound. -/
theorem heat_tsum_summable {D : VariationalEigenData emb B} (W : WeylLowerBound D)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-t * D.eigval (n + 1))) := by
  have hexp1 : Real.exp (-t * W.c) < 1 := by
    rw [Real.exp_lt_one_iff]
    have htc : 0 < t * W.c := mul_pos ht W.c_pos
    linarith
  have hgeo : Summable (fun n : ℕ => (Real.exp (-t * W.c)) ^ (n + 1)) := by
    have hbase : Summable (fun n : ℕ => (Real.exp (-t * W.c)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hexp1
    have h4 := Summable.comp_injective hbase
      (show Function.Injective (fun n : ℕ => n + 1) from fun a b h => Nat.add_right_cancel h)
    have h5 : (fun n : ℕ => (Real.exp (-t * W.c)) ^ (n + 1))
        = ((fun n : ℕ => (Real.exp (-t * W.c)) ^ n) ∘ (fun n : ℕ => n + 1)) := by
      funext n; rfl
    rw [h5]; exact h4
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_ hgeo
  intro n
  have hle : -t * D.eigval (n + 1) ≤ -t * (W.c * ((n : ℝ) + 1)) :=
    mul_le_mul_of_nonpos_left (W.lower n) (by linarith)
  have hexp_eq : Real.exp (-t * (W.c * ((n : ℝ) + 1)))
      = (Real.exp (-t * W.c)) ^ (n + 1) := by
    have e1 : -t * (W.c * ((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ) * (-t * W.c) := by
      push_cast; ring
    rw [e1, Real.exp_nat_mul]
  calc Real.exp (-t * D.eigval (n + 1))
      ≤ Real.exp (-t * (W.c * ((n : ℝ) + 1))) := Real.exp_le_exp.mpr hle
    _ = (Real.exp (-t * W.c)) ^ (n + 1) := hexp_eq

end EigenGrowth

end ArithCoh.Archimedean