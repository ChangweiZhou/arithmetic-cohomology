module

public import RequestProject.Jorgenson.ForwardFinitePeriodCoercivity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The actual one-node polarization determinant

Source candidate awaiting a focused kernel receipt. The block matrix is
constructed from the same transverse matrix and shift as the theta Schur
bound. Its determinant is derived by triangular factorization, without an
invertibility assumption. The actual compact geometric period matrix still
has to be identified with this block.
-/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology Matrix

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- The real one-node period block in completed-square coordinates. -/
def finiteSchurPeriodBlock (g : ℕ) (A : Matrix (Fin g) (Fin g) ℝ)
    (d : Fin g → ℝ) (κ : ℝ) : Matrix (Fin g ⊕ Fin 1) (Fin g ⊕ Fin 1) ℝ :=
  let B : Matrix (Fin g) (Fin 1) ℝ := fun i _ => d i
  let D : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => κ
  Matrix.fromBlocks A (A * B) (B.transpose * A) (B.transpose * A * B + D)

/-- Exact block determinant, valid even for singular transverse matrices
and in transverse dimension zero. -/
theorem finiteSchurPeriodBlock_det (g : ℕ) (A : Matrix (Fin g) (Fin g) ℝ)
    (d : Fin g → ℝ) (κ : ℝ) :
    (finiteSchurPeriodBlock g A d κ).det = A.det * κ := by
  let B : Matrix (Fin g) (Fin 1) ℝ := fun i _ => d i
  let D : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => κ
  have hfactor : finiteSchurPeriodBlock g A d κ =
      Matrix.fromBlocks 1 0 B.transpose 1 * Matrix.fromBlocks A 0 0 D *
        Matrix.fromBlocks 1 B 0 1 := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
    rfl
  rw [hfactor, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁]
  simp [D, Matrix.det_fin_one]

/-- Entrywise convergence gives determinant convergence by its finite
permutation formula; no matrix-topology umbrella import is needed. -/
theorem finitePeriod_det_tendsto {α : Type*} (l : Filter α) (g : ℕ)
    (A : α → Matrix (Fin g) (Fin g) ℝ) (A0 : Matrix (Fin g) (Fin g) ℝ)
    (hA : ∀ i j, Tendsto (fun t => A t i j) l (𝓝 (A0 i j))) :
    Tendsto (fun t => (A t).det) l (𝓝 A0.det) := by
  classical
  simp only [Matrix.det_apply]
  apply tendsto_finset_sum
  intro σ _
  exact (tendsto_finset_prod Finset.univ (fun i _ => hA (σ i) i)).const_smul
    (Equiv.Perm.sign σ)

/-- The logarithmic normal factor is one half of log kappa, because the
polarization in the squared theta norm is the square root of the determinant. -/
theorem finitePolarization_log_identity (a κ r : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) (hr : 0 < r) :
    Real.log (Real.sqrt (a * κ) * r) - Real.log κ / 2 =
      Real.log (Real.sqrt a * r) := by
  rw [Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr (mul_pos ha hκ))) (ne_of_gt hr),
    Real.log_sqrt (mul_pos ha hκ).le, Real.log_mul (ne_of_gt ha) (ne_of_gt hκ),
    Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr ha)) (ne_of_gt hr),
    Real.log_sqrt ha.le]
  ring

/-- The normalized squared theta norm has the actual one-node
polarization logarithm. The conclusion is derived from the infinite series,
entrywise period convergence and an exact determinant computation.
The limiting positive determinant and geometric coefficient identification
remain visible inputs. -/
theorem finiteTheta_one_node_log_polarization {α : Type*} (l : Filter α) (g : ℕ)
    (Q : α → ℤ → (Fin g → ℤ) → ℂ) (Q0 : (Fin g → ℤ) → ℂ)
    (A : α → Matrix (Fin g) (Fin g) ℝ) (A0 : Matrix (Fin g) (Fin g) ℝ)
    (d : α → Fin g → ℝ) (κ : α → ℝ) (c0 : ℝ) (hc0 : 0 < c0)
    (hκ : Tendsto κ l atTop)
    (hA0 : ∀ v : Fin g → ℝ,
      c0 * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, A0 i j * v i * v j)
    (hAlim : ∀ i j, Tendsto (fun t => A t i j) l (𝓝 (A0 i j)))
    (hdet0 : 0 < A0.det)
    (hIm : ∀ᶠ t in l, ∀ n m,
      (Q t n m).im = fullBlockQuadratic Finset.univ (A t)
        (fun i => (m i : ℝ)) (d t) (κ t) (n : ℝ))
    (hzero : ∀ m, Tendsto (fun t => Q t 0 m) l (𝓝 (Q0 m)))
    (hne : (∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m) ≠ 0) :
    Tendsto
      (fun t => Real.log
        (Real.sqrt (finiteSchurPeriodBlock g (A t) (d t) (κ t)).det *
          ‖∑' p : ℤ × (Fin g → ℤ), finiteThetaTerm g (Q t p.1) p.2‖ ^ 2) -
        Real.log (κ t) / 2)
      l (𝓝 (Real.log
        (Real.sqrt A0.det * ‖∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m‖ ^ 2))) := by
  have htheta := finiteTheta_one_node_of_convergent_schur l g Q Q0 A A0 d κ
    c0 hc0 hκ hA0 hAlim hIm hzero
  have hn := htheta.norm.pow 2
  have hn0 : 0 < ‖∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hd := finitePeriod_det_tendsto l g A A0 hAlim
  have hbase := (hd.sqrt.mul hn).log
    (ne_of_gt (mul_pos (Real.sqrt_pos.mpr hdet0) hn0))
  apply hbase.congr'
  have hdpos : ∀ᶠ t in l, 0 < (A t).det := hd.eventually (lt_mem_nhds hdet0)
  have hnpos : ∀ᶠ t in l,
      0 < ‖∑' p : ℤ × (Fin g → ℤ), finiteThetaTerm g (Q t p.1) p.2‖ ^ 2 :=
    hn.eventually (lt_mem_nhds hn0)
  have hkpos : ∀ᶠ t in l, 0 < κ t := hκ.eventually (eventually_gt_atTop 0)
  filter_upwards [hdpos, hnpos, hkpos] with t hdt hnt hkt
  rw [finiteSchurPeriodBlock_det]
  exact (finitePolarization_log_identity (A t).det (κ t) _ hdt hkt hnt).symm

end ArithCoh.Jorgenson.ForwardThetaGaussian
