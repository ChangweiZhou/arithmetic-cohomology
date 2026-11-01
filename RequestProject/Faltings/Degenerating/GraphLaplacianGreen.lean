module

public import RequestProject.Faltings.Degenerating.GraphGreen
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The graph Laplacian Green function, constructed (Faltings 2021, §5)

We construct the graph Green's function axiomatized in `GraphGreenData`
(`GraphGreen.lean`) by finite-dimensional linear algebra, discharging its
*existence*:

* the oriented incidence matrix `d` of the dual graph (loops contribute 0);
* the weighted Laplacian `Δ(s) = dᵀ · diag(s⁻¹) · d` on `ℝ^V` (the paper's
  `Δ(s) = d s⁻¹ dᵗ`), proved symmetric and positive semidefinite, with the
  quadratic form `x ⬝ᵥ (Δ(s) *ᵥ x) = ∑_e s_e⁻¹ ((d *ᵥ x)_e)²`;
* the Green matrix `G(s) = (Δ(s) + P)⁻¹ − P`, where `P` is the averaging
  projection onto constants; `Δ(s) + P` is positive definite (hence a unit)
  given the kernel hypothesis below;
* proved: `G` symmetric, `Δ(s) · G(s) = 1 − P` (the discrete Green PDE),
  `G(c·s) = c • G(s)` (homogeneity), and `G(s)(A,A) ≥ 0`.

With the paper's sign convention `g_Γ := −G`, the minimum-principle
consequence `g_Γ(A,A) ≤ 0` recorded in `GraphGreenData.g_diag` is therefore
PROVED here — it follows from positive semidefiniteness, no analysis.

The exact remaining input is isolated as `GreenKernelHyp`: the kernel of
the incidence matrix is the constants (i.e. the dual graph is connected).
The *metric-graph* identities (Lemma 3 repackaging, Lemma 6's shift — Zhang
[9] metrized-graph analysis) and the §5 interpolation analysis remain named
elsewhere, honestly.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators
open scoped Matrix

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Oriented incidence matrix of the dual graph: `+1` at the target,
`-1` at the source, `0` elsewhere. Loops contribute `0` (the two terms
cancel). -/
noncomputable def incidenceMatrix (inp : DegenerationInput V E) : Matrix E V ℝ :=
  fun e v => (if v = inp.graph.tgt e then (1:ℝ) else 0)
    - (if v = inp.graph.src e then 1 else 0)

/-- The incidence matrix kills constants: each row sums to `0`. -/
theorem incidenceMatrix_mulVec_const (inp : DegenerationInput V E) (c : ℝ) :
    incidenceMatrix inp *ᵥ (fun _ => c) = 0 := by
  funext e
  have hfactor : ∑ v : V, incidenceMatrix inp e v * c
      = c * ∑ v : V, incidenceMatrix inp e v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hsum : ∑ v : V, incidenceMatrix inp e v = 0 := by
    have h1 : ∑ v : V, (if v = inp.graph.tgt e then (1:ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq' Finset.univ (inp.graph.tgt e) (fun _ => (1:ℝ))]
      simp
    have h2 : ∑ v : V, (if v = inp.graph.src e then (1:ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq' Finset.univ (inp.graph.src e) (fun _ => (1:ℝ))]
      simp
    have hsplit : ∑ v : V, incidenceMatrix inp e v
        = ∑ v : V, (if v = inp.graph.tgt e then (1:ℝ) else 0)
          - ∑ v : V, (if v = inp.graph.src e then (1:ℝ) else 0) := by
      unfold incidenceMatrix
      rw [← Finset.sum_sub_distrib]
    rw [hsplit, h1, h2, sub_self]
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [hfactor, hsum, mul_zero]

/-- The weighted graph Laplacian `Δ(s) = dᵀ · diag(s⁻¹) · d` on `ℝ^V`
(the paper's `Δ(s) = d s⁻¹ dᵗ`, §5). -/
noncomputable def graphLaplacian (inp : DegenerationInput V E) (s : E → ℝ) :
    Matrix V V ℝ :=
  (incidenceMatrix inp)ᵀ * Matrix.diagonal (fun e => (s e)⁻¹) * incidenceMatrix inp

/-- The Laplacian is symmetric. -/
theorem graphLaplacian_symmetric (inp : DegenerationInput V E) (s : E → ℝ) :
    (graphLaplacian inp s)ᵀ = graphLaplacian inp s := by
  unfold graphLaplacian
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Quadratic form of the Laplacian:
`x ⬝ᵥ (Δ(s) *ᵥ x) = ∑_e s_e⁻¹ ((d *ᵥ x)_e)²`. -/
theorem graphLaplacian_quadForm (inp : DegenerationInput V E) (s : E → ℝ) (x : V → ℝ) :
    x ⬝ᵥ ((graphLaplacian inp s) *ᵥ x)
      = ∑ e, (s e)⁻¹ * ((incidenceMatrix inp *ᵥ x) e)^2 := by
  have h1 : (graphLaplacian inp s) *ᵥ x
      = (incidenceMatrix inp)ᵀ *ᵥ
        (Matrix.diagonal (fun e => (s e)⁻¹) *ᵥ (incidenceMatrix inp *ᵥ x)) := by
    unfold graphLaplacian
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Matrix.mulVec_diagonal]
  ring

/-- The Laplacian is positive semidefinite for positive parameters. -/
theorem graphLaplacian_nonneg (inp : DegenerationInput V E) (s : E → ℝ)
    (hpos : ∀ e, 0 < s e) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ ((graphLaplacian inp s) *ᵥ x) := by
  rw [graphLaplacian_quadForm]
  refine Finset.sum_nonneg (fun e _ => ?_)
  exact mul_nonneg (le_of_lt (inv_pos.mpr (hpos e))) (sq_nonneg _)

/-- Vanishing quadratic form forces vanishing incidence action. -/
theorem quadForm_eq_zero_imp_incidence (inp : DegenerationInput V E) (s : E → ℝ)
    (hpos : ∀ e, 0 < s e) (x : V → ℝ)
    (h0 : x ⬝ᵥ ((graphLaplacian inp s) *ᵥ x) = 0) :
    incidenceMatrix inp *ᵥ x = 0 := by
  rw [graphLaplacian_quadForm] at h0
  have hnn : ∀ e ∈ (Finset.univ : Finset E),
      0 ≤ (s e)⁻¹ * ((incidenceMatrix inp *ᵥ x) e)^2 :=
    fun e _ => mul_nonneg (le_of_lt (inv_pos.mpr (hpos e))) (sq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0
  funext e
  have he := hall e (Finset.mem_univ e)
  have hpos' : (s e)⁻¹ ≠ 0 := ne_of_gt (inv_pos.mpr (hpos e))
  rcases mul_eq_zero.mp he with h | h
  · exact absurd h hpos'
  · have hz : (incidenceMatrix inp *ᵥ x) e = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp h
    simpa using hz

/-- The Laplacian kills constants. -/
theorem graphLaplacian_mulVec_const (inp : DegenerationInput V E) (s : E → ℝ) (c : ℝ) :
    graphLaplacian inp s *ᵥ (fun _ => c) = 0 := by
  have h1 : (graphLaplacian inp s) *ᵥ (fun _ => c)
      = (incidenceMatrix inp)ᵀ *ᵥ
        (Matrix.diagonal (fun e => (s e)⁻¹) *ᵥ (incidenceMatrix inp *ᵥ (fun _ => c))) := by
    unfold graphLaplacian
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [h1, incidenceMatrix_mulVec_const, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Connectedness of the dual graph, as the exact linear-algebra input:
the kernel of the incidence matrix is the constants. (Follows from graph
connectedness of the special fiber; not proved here.) -/
def GreenKernelHyp (inp : DegenerationInput V E) : Prop :=
  ∀ x : V → ℝ, incidenceMatrix inp *ᵥ x = 0 → ∃ c : ℝ, x = fun _ => c

/-! ## The averaging projection and positive definiteness -/

/-- Averaging projection onto constants: `P = n⁻¹ • 𝟙` (entrywise). -/
noncomputable def avgProj [Fintype V] : Matrix V V ℝ :=
  Matrix.of fun _ _ => (Fintype.card V : ℝ)⁻¹

theorem avgProj_mulVec [Nonempty V] (x : V → ℝ) :
    (avgProj : Matrix V V ℝ) *ᵥ x = fun _ => (∑ j, x j) / (Fintype.card V : ℝ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, avgProj, Matrix.of_apply]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

theorem avgProj_transpose [Fintype V] : (avgProj : Matrix V V ℝ)ᵀ = avgProj := by
  funext i j
  simp [avgProj, Matrix.transpose_apply]

/-- Rows of the Laplacian sum to zero. -/
theorem graphLaplacian_row_sum (inp : DegenerationInput V E) (s : E → ℝ) (i : V) :
    ∑ k : V, graphLaplacian inp s i k = 0 := by
  have h := congrFun (graphLaplacian_mulVec_const inp s 1) i
  have hexpand : ((graphLaplacian inp s) *ᵥ (fun _ => (1:ℝ))) i
      = ∑ k : V, graphLaplacian inp s i k := by
    simp [Matrix.mulVec, dotProduct]
  rw [hexpand] at h
  simpa using h

theorem graphLaplacian_mul_avgProj (inp : DegenerationInput V E) (s : E → ℝ) :
    graphLaplacian inp s * (avgProj : Matrix V V ℝ) = 0 := by
  funext i j
  have hfactor : ∑ k : V, graphLaplacian inp s i k * (Fintype.card V : ℝ)⁻¹
      = (∑ k : V, graphLaplacian inp s i k) * (Fintype.card V : ℝ)⁻¹ := by
    rw [Finset.sum_mul]
  have hentry : (graphLaplacian inp s * (avgProj : Matrix V V ℝ)) i j
      = ∑ k : V, graphLaplacian inp s i k * (Fintype.card V : ℝ)⁻¹ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [avgProj]
    rfl
  rw [hentry, hfactor, graphLaplacian_row_sum inp s i, zero_mul]
  rfl

theorem avgProj_mul_graphLaplacian (inp : DegenerationInput V E) (s : E → ℝ) :
    (avgProj : Matrix V V ℝ) * graphLaplacian inp s = 0 := by
  have hsym := graphLaplacian_symmetric inp s
  funext i j
  have hfactor : ∑ k : V, (Fintype.card V : ℝ)⁻¹ * graphLaplacian inp s k j
      = (Fintype.card V : ℝ)⁻¹ * ∑ k : V, graphLaplacian inp s k j := by
    rw [Finset.mul_sum]
  have hentry : ((avgProj : Matrix V V ℝ) * graphLaplacian inp s) i j
      = ∑ k : V, (Fintype.card V : ℝ)⁻¹ * graphLaplacian inp s k j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [avgProj]
    rfl
  have hcol : ∑ k : V, graphLaplacian inp s k j = 0 := by
    have hentry2 : ∀ k : V, graphLaplacian inp s k j = graphLaplacian inp s j k := by
      intro k
      have hkj := congrFun (congrFun hsym k) j
      rw [Matrix.transpose_apply] at hkj
      exact hkj.symm
    rw [Finset.sum_congr rfl (fun k _ => hentry2 k)]
    exact graphLaplacian_row_sum inp s j
  rw [hentry, hfactor, hcol, mul_zero]
  rfl

theorem avgProj_idem [Nonempty V] : (avgProj : Matrix V V ℝ) * avgProj = avgProj := by
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Fintype.card_pos (α := V))
  funext i j
  simp only [Matrix.mul_apply, avgProj, Matrix.of_apply]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `Δ(s) + P` is positive definite. -/
theorem add_avgProj_posDef [Nonempty V] (inp : DegenerationInput V E)
    (s : E → ℝ) (hpos : ∀ e, 0 < s e) (hker : GreenKernelHyp inp)
    (x : V → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (((graphLaplacian inp s + avgProj : Matrix V V ℝ)) *ᵥ x) := by
  have hcard_pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have h1 : 0 ≤ x ⬝ᵥ ((graphLaplacian inp s) *ᵥ x) := graphLaplacian_nonneg inp s hpos x
  have h2 : 0 ≤ x ⬝ᵥ ((avgProj : Matrix V V ℝ) *ᵥ x) := by
    rw [avgProj_mulVec]
    have hexpand : x ⬝ᵥ (fun _ => (∑ j, x j) / (Fintype.card V : ℝ))
        = (∑ j, x j)^2 / (Fintype.card V : ℝ) := by
      show ∑ i, x i * ((∑ j, x j) / (Fintype.card V : ℝ)) = _
      rw [← Finset.sum_mul]
      ring
    rw [hexpand]
    exact div_nonneg (sq_nonneg _) (le_of_lt hcard_pos)
  have hsplit : x ⬝ᵥ (((graphLaplacian inp s + avgProj : Matrix V V ℝ)) *ᵥ x)
      = x ⬝ᵥ ((graphLaplacian inp s) *ᵥ x) + x ⬝ᵥ ((avgProj : Matrix V V ℝ) *ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [hsplit]
  by_contra hcon
  push_neg at hcon
  have heq0 : x ⬝ᵥ ((graphLaplacian inp s) *ᵥ x)
      + x ⬝ᵥ ((avgProj : Matrix V V ℝ) *ᵥ x) = 0 := by linarith [add_nonneg h1 h2]
  have hlap0 : x ⬝ᵥ ((graphLaplacian inp s) *ᵥ x) = 0 := by linarith
  have havg0 : x ⬝ᵥ ((avgProj : Matrix V V ℝ) *ᵥ x) = 0 := by linarith
  have hdx0 : incidenceMatrix inp *ᵥ x = 0 :=
    quadForm_eq_zero_imp_incidence inp s hpos x hlap0
  obtain ⟨c, hc⟩ := hker x hdx0
  have hsum : ∑ j, x j = (Fintype.card V : ℝ) * c := by
    rw [hc]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdiv : (∑ j, x j) / (Fintype.card V : ℝ) = c := by
    rw [hsum, div_eq_iff hcard_ne]
    ring
  have havg : x ⬝ᵥ ((avgProj : Matrix V V ℝ) *ᵥ x) = (Fintype.card V : ℝ) * c^2 := by
    rw [avgProj_mulVec, hdiv]
    unfold dotProduct
    have hterm : ∀ i : V, x i * c = c^2 := by
      intro i
      rw [hc]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnc : (Fintype.card V : ℝ) * c^2 = 0 := by rw [← havg]; exact havg0
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hnc with h | h
    · exact absurd h hcard_ne
    · exact (pow_eq_zero_iff two_ne_zero).mp h
  apply hx
  funext v
  rw [hc, hc0]
  rfl

/-- `Δ(s) + P` is a unit (invertible). -/
theorem isUnit_add_avgProj [Nonempty V] (inp : DegenerationInput V E)
    (s : E → ℝ) (hpos : ∀ e, 0 < s e) (hker : GreenKernelHyp inp) :
    IsUnit (graphLaplacian inp s + avgProj : Matrix V V ℝ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : (graphLaplacian inp s + avgProj : Matrix V V ℝ) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  by_contra hne
  push_neg at hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hpos' := add_avgProj_posDef inp s hpos hker (x - y) hsub
  rw [h0, dotProduct_zero] at hpos'
  exact lt_irrefl 0 hpos'

/-! ## The Green matrix -/

/-- The Green matrix `G(s) = (Δ(s) + P)⁻¹ − P`. -/
noncomputable def greenMatrix [Nonempty V] (inp : DegenerationInput V E) (s : E → ℝ)
    (hpos : ∀ e, 0 < s e) (hker : GreenKernelHyp inp) : Matrix V V ℝ :=
  (graphLaplacian inp s + avgProj)⁻¹ - avgProj

/-- Scalar-matrix entry helper. -/
theorem smul_matrix_apply (c : ℝ) (M : Matrix V V ℝ) (i j : V) :
    (c • M) i j = c * M i j := by
  rw [show (c • M) i j = c • M i j from rfl, smul_eq_mul]

/-- The Green matrix is symmetric. -/
theorem greenMatrix_symmetric [Nonempty V] (inp : DegenerationInput V E) (s : E → ℝ)
    (hpos : ∀ e, 0 < s e) (hker : GreenKernelHyp inp) :
    (greenMatrix inp s hpos hker)ᵀ = greenMatrix inp s hpos hker := by
  have hsymS : (graphLaplacian inp s + avgProj : Matrix V V ℝ)ᵀ
      = graphLaplacian inp s + avgProj := by
    rw [Matrix.transpose_add, graphLaplacian_symmetric, avgProj_transpose]
  unfold greenMatrix
  rw [Matrix.transpose_sub, Matrix.transpose_nonsing_inv, hsymS, avgProj_transpose]

/-- The discrete Green PDE: `Δ(s) · G(s) = 1 − P`. -/
theorem greenMatrix_pde [Nonempty V] (inp : DegenerationInput V E) (s : E → ℝ)
    (hpos : ∀ e, 0 < s e) (hker : GreenKernelHyp inp) :
    graphLaplacian inp s * greenMatrix inp s hpos hker
      = 1 - (avgProj : Matrix V V ℝ) := by
  have hU := isUnit_add_avgProj inp s hpos hker
  have hdet : IsUnit (graphLaplacian inp s + avgProj : Matrix V V ℝ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact hU
  have hPΔ : (avgProj : Matrix V V ℝ) * graphLaplacian inp s = 0 :=
    avgProj_mul_graphLaplacian inp s
  have hΔP : graphLaplacian inp s * (avgProj : Matrix V V ℝ) = 0 :=
    graphLaplacian_mul_avgProj inp s
  have hPP : (avgProj : Matrix V V ℝ) * avgProj = avgProj := avgProj_idem
  have hPinv : (avgProj : Matrix V V ℝ) * (graphLaplacian inp s + avgProj)⁻¹ = avgProj := by
    have h : (avgProj : Matrix V V ℝ) * (graphLaplacian inp s + avgProj) = avgProj := by
      rw [Matrix.mul_add, hPΔ, hPP, zero_add]
    have h2 := congrArg (· * (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹) h
    simp only [] at h2
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] at h2
    exact h2.symm
  have hΔinv : graphLaplacian inp s * (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹
      = 1 - (avgProj : Matrix V V ℝ) := by
    have hdecomp : graphLaplacian inp s
        = (graphLaplacian inp s + avgProj : Matrix V V ℝ) - avgProj := by
      abel
    nth_rewrite 1 [hdecomp]
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hdet, hPinv]
  unfold greenMatrix
  rw [Matrix.mul_sub, hΔinv, hΔP, sub_zero]

/-- The Laplacian scales as `Δ(c·s) = c⁻¹ • Δ(s)`. -/
theorem graphLaplacian_smul (inp : DegenerationInput V E) (s : E → ℝ) (c : ℝ) :
    graphLaplacian inp (fun e => c * s e) = c⁻¹ • graphLaplacian inp s := by
  have hdiag : Matrix.diagonal (fun e => ((fun e => c * s e) e)⁻¹)
      = c⁻¹ • Matrix.diagonal (fun e => (s e)⁻¹) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have h1 : Matrix.diagonal (fun e => ((fun e => c * s e) e)⁻¹) i i
          = (c * s i)⁻¹ :=
        Matrix.diagonal_apply_eq _ _
      have h2 : (c⁻¹ • Matrix.diagonal (fun e => (s e)⁻¹)) i i
          = c⁻¹ * (s i)⁻¹ := by
        rw [smul_matrix_apply, Matrix.diagonal_apply_eq]
      rw [h1, h2, mul_inv]
    · rw [Matrix.diagonal_apply_ne _ hij, smul_matrix_apply,
        Matrix.diagonal_apply_ne _ hij, mul_zero]
  unfold graphLaplacian
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

/-- Homogeneity of the Green matrix: `G(c·s) = c • G(s)`. -/
theorem greenMatrix_homog [Nonempty V] (inp : DegenerationInput V E) (s : E → ℝ)
    (hpos : ∀ e, 0 < s e) (hker : GreenKernelHyp inp)
    (c : ℝ) (hc : 0 < c) :
    greenMatrix inp (fun e => c * s e) (fun e => mul_pos hc (hpos e)) hker
      = c • greenMatrix inp s hpos hker := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hU := isUnit_add_avgProj inp s hpos hker
  have hdet : IsUnit (graphLaplacian inp s + avgProj : Matrix V V ℝ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact hU
  have hPΔ : (avgProj : Matrix V V ℝ) * graphLaplacian inp s = 0 :=
    avgProj_mul_graphLaplacian inp s
  have hΔP : graphLaplacian inp s * (avgProj : Matrix V V ℝ) = 0 :=
    graphLaplacian_mul_avgProj inp s
  have hPP : (avgProj : Matrix V V ℝ) * avgProj = avgProj := avgProj_idem
  have hPinv : (avgProj : Matrix V V ℝ) * (graphLaplacian inp s + avgProj)⁻¹ = avgProj := by
    have h : (avgProj : Matrix V V ℝ) * (graphLaplacian inp s + avgProj) = avgProj := by
      rw [Matrix.mul_add, hPΔ, hPP, zero_add]
    have h2 := congrArg (· * (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹) h
    simp only [] at h2
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] at h2
    exact h2.symm
  have hΔinv : graphLaplacian inp s * (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹
      = 1 - (avgProj : Matrix V V ℝ) := by
    have hdecomp : graphLaplacian inp s
        = (graphLaplacian inp s + avgProj : Matrix V V ℝ) - avgProj := by
      abel
    nth_rewrite 1 [hdecomp]
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hdet, hPinv]
  have hinv : (graphLaplacian inp (fun e => c * s e) + (avgProj : Matrix V V ℝ))⁻¹
      = c • (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹
        - (c - 1) • (avgProj : Matrix V V ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [graphLaplacian_smul]
    have e1 : (c⁻¹ • graphLaplacian inp s + (avgProj : Matrix V V ℝ))
          * (c • (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹)
        = (1 - (avgProj : Matrix V V ℝ)) + c • (avgProj : Matrix V V ℝ) := by
      have t1 : (c⁻¹ • graphLaplacian inp s)
            * (c • (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹)
          = 1 - (avgProj : Matrix V V ℝ) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ hcne, one_smul, hΔinv]
      have t2 : (avgProj : Matrix V V ℝ)
            * (c • (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹)
          = c • (avgProj : Matrix V V ℝ) := by
        rw [Matrix.mul_smul, hPinv]
      rw [Matrix.add_mul, t1, t2]
    have e2 : (c⁻¹ • graphLaplacian inp s + (avgProj : Matrix V V ℝ))
          * ((c - 1) • (avgProj : Matrix V V ℝ))
        = (c - 1) • (avgProj : Matrix V V ℝ) := by
      have u1 : (c⁻¹ • graphLaplacian inp s) * ((c - 1) • (avgProj : Matrix V V ℝ)) = 0 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, hΔP, smul_zero, smul_zero]
      have u2 : (avgProj : Matrix V V ℝ) * ((c - 1) • (avgProj : Matrix V V ℝ))
          = (c - 1) • (avgProj : Matrix V V ℝ) := by
        rw [Matrix.mul_smul, hPP]
      rw [Matrix.add_mul, u1, u2, zero_add]
    rw [Matrix.mul_sub, e1, e2]
    have hsmul : c • (avgProj : Matrix V V ℝ) - (c - 1) • (avgProj : Matrix V V ℝ)
        = (avgProj : Matrix V V ℝ) := by module
    rw [add_sub_assoc, hsmul, sub_add_cancel]
  unfold greenMatrix
  rw [hinv]
  module

/-! ## Diagonal nonnegativity and the constructed Green data -/

/-- The inverse of a positive definite matrix is positive semidefinite. -/
theorem nonsing_inv_nonneg [Nonempty V] (M : Matrix V V ℝ)
    (hM : ∀ x : V → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x))
    (hdet : IsUnit M.det) (w : V → ℝ) :
    0 ≤ w ⬝ᵥ (M⁻¹ *ᵥ w) := by
  by_cases hw : w = 0
  · rw [hw, Matrix.mulVec_zero, dotProduct_zero]
  · have hw_eq : M *ᵥ (M⁻¹ *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have key : w ⬝ᵥ (M⁻¹ *ᵥ w) = (M⁻¹ *ᵥ w) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ w)) :=
      calc w ⬝ᵥ (M⁻¹ *ᵥ w)
          = (M *ᵥ (M⁻¹ *ᵥ w)) ⬝ᵥ (M⁻¹ *ᵥ w) := by rw [hw_eq]
        _ = (M⁻¹ *ᵥ w) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ w)) := dotProduct_comm _ _
    rw [key]
    by_cases hu0 : M⁻¹ *ᵥ w = 0
    · rw [hu0, zero_dotProduct]
    · exact le_of_lt (hM _ hu0)

/-- The Green matrix has nonnegative diagonal: `G(s)(A,A) ≥ 0`.
Proof: with `z = e_A − 𝟙/n`, `G(A,A) = z ⬝ᵥ ((Δ+P)⁻¹ *ᵥ z) ≥ 0`
since `(Δ+P)⁻¹` is positive semidefinite and `G·𝟙 = 0`. -/
theorem greenMatrix_diag_nonneg [Nonempty V] (inp : DegenerationInput V E) (s : E → ℝ)
    (hpos : ∀ e, 0 < s e) (hker : GreenKernelHyp inp) (A : V) :
    0 ≤ greenMatrix inp s hpos hker A A := by
  have hcard_pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hdet : IsUnit (graphLaplacian inp s + avgProj : Matrix V V ℝ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_add_avgProj inp s hpos hker
  have hP1 : (avgProj : Matrix V V ℝ) *ᵥ (fun _ => (1:ℝ)) = (fun _ => (1:ℝ)) := by
    rw [avgProj_mulVec]
    funext i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hcard_ne
  have hMinv1 : (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹ *ᵥ (fun _ => (1:ℝ))
      = (fun _ => (1:ℝ)) := by
    have hM1 : (graphLaplacian inp s + avgProj : Matrix V V ℝ) *ᵥ (fun _ => (1:ℝ))
        = (fun _ => (1:ℝ)) := by
      rw [Matrix.add_mulVec, graphLaplacian_mulVec_const _ _ 1, hP1, zero_add]
    calc (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹ *ᵥ (fun _ => (1:ℝ))
        = (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹ *ᵥ
          ((graphLaplacian inp s + avgProj : Matrix V V ℝ) *ᵥ (fun _ => (1:ℝ))) := by
          rw [hM1]
      _ = ((graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹
          * (graphLaplacian inp s + avgProj : Matrix V V ℝ)) *ᵥ (fun _ => (1:ℝ)) := by
          rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix V V ℝ) *ᵥ (fun _ => (1:ℝ)) := by
          rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (fun _ => (1:ℝ)) := Matrix.one_mulVec _
  have hG1 : greenMatrix inp s hpos hker *ᵥ (fun _ => (1:ℝ)) = 0 := by
    unfold greenMatrix
    rw [Matrix.sub_mulVec, hMinv1, hP1, sub_self]
  set e : V → ℝ := fun v => if v = A then (1:ℝ) else 0 with he
  set z : V → ℝ := fun v => e v - (Fintype.card V : ℝ)⁻¹ with hz
  have hsum_e : ∑ v : V, e v = 1 := by
    rw [he, Finset.sum_ite_eq' Finset.univ A (fun _ => (1:ℝ))]
    simp
  have hsum_z : ∑ v : V, z v = 0 := by
    rw [hz, Finset.sum_sub_distrib, hsum_e, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_inv_cancel₀ hcard_ne, sub_self]
  have heval : ∀ w : V → ℝ, e ⬝ᵥ w = w A := by
    intro w
    have hterm : ∀ v : V, e v * w v = (if v = A then w v else 0) := by
      intro v
      rw [he]
      by_cases h : v = A <;> simp [h]
    unfold dotProduct
    rw [Finset.sum_congr rfl (fun v _ => hterm v),
      Finset.sum_ite_eq' Finset.univ A (fun v => w v)]
    simp
  have hGAA : greenMatrix inp s hpos hker A A
      = z ⬝ᵥ (greenMatrix inp s hpos hker *ᵥ z) := by
    have h1 : greenMatrix inp s hpos hker A A
        = e ⬝ᵥ (greenMatrix inp s hpos hker *ᵥ e) := by
      rw [heval]
      congr 1
      have hterm : ∀ v : V, greenMatrix inp s hpos hker A v * e v
          = (if v = A then greenMatrix inp s hpos hker A v else 0) := by
        intro v
        rw [he]
        simp only []
        by_cases h : v = A
        · rw [if_pos h, if_pos h, mul_one]
        · rw [if_neg h, if_neg h, mul_zero]
      unfold Matrix.mulVec dotProduct
      rw [Finset.sum_congr rfl (fun v _ => hterm v),
        Finset.sum_ite_eq' Finset.univ A (fun v => greenMatrix inp s hpos hker A v)]
      simp
    have hez : e = z + fun _ => (Fintype.card V : ℝ)⁻¹ := by
      funext v
      simp only [hz, Pi.add_apply]
      ring
    have hGc : greenMatrix inp s hpos hker *ᵥ (fun _ => (Fintype.card V : ℝ)⁻¹) = 0 := by
      funext i
      have hrow : ∑ j, greenMatrix inp s hpos hker i j = 0 := by
        have h := congrFun hG1 i
        simpa [Matrix.mulVec, dotProduct] using h
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Finset.sum_mul, hrow, zero_mul]
    have hGz : greenMatrix inp s hpos hker *ᵥ e
        = greenMatrix inp s hpos hker *ᵥ z := by
      rw [hez, Matrix.mulVec_add, hGc, add_zero]
    have hdecomp : e ⬝ᵥ (greenMatrix inp s hpos hker *ᵥ z)
        = z ⬝ᵥ (greenMatrix inp s hpos hker *ᵥ z) := by
      rw [hez, add_dotProduct]
      have h1dot : (fun _ => (1:ℝ)) ⬝ᵥ (greenMatrix inp s hpos hker *ᵥ z) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← greenMatrix_symmetric inp s hpos hker,
          Matrix.vecMul_transpose, hG1, zero_dotProduct]
      have horth : (fun _ => (Fintype.card V : ℝ)⁻¹)
            ⬝ᵥ (greenMatrix inp s hpos hker *ᵥ z) = 0 := by
        have hexpand : (fun _ => (Fintype.card V : ℝ)⁻¹)
              ⬝ᵥ (greenMatrix inp s hpos hker *ᵥ z)
            = (Fintype.card V : ℝ)⁻¹
              * ((fun _ => (1:ℝ)) ⬝ᵥ (greenMatrix inp s hpos hker *ᵥ z)) := by
          unfold dotProduct
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => by ring)
        rw [hexpand, h1dot, mul_zero]
      rw [horth, add_zero]
    rw [h1, hGz]
    exact hdecomp
  have hPz : (avgProj : Matrix V V ℝ) *ᵥ z = 0 := by
    rw [avgProj_mulVec, hsum_z, zero_div]
    rfl
  have hGM : greenMatrix inp s hpos hker *ᵥ z
      = (graphLaplacian inp s + avgProj : Matrix V V ℝ)⁻¹ *ᵥ z := by
    unfold greenMatrix
    rw [Matrix.sub_mulVec, hPz, sub_zero]
  rw [hGAA, hGM]
  exact nonsing_inv_nonneg _ (fun x hx => add_avgProj_posDef inp s hpos hker x hx) hdet z

/-! ## The constructed Green data -/

/-- The Laplacian Green function as a kernel, with the paper's sign
convention `g_Γ := −G` (so that `g_Γ(A,A) ≤ 0`). Zero for non-positive
parameters (the data is only used at `s_e > 0`). -/
noncomputable def laplacianGreenFun [Nonempty V] (inp : DegenerationInput V E)
    (hker : GreenKernelHyp inp) (s : E → ℝ) : V → V → ℝ :=
  fun A B => if h : ∀ e, 0 < s e then -(greenMatrix inp s h hker A B) else 0

theorem laplacianGreenFun_symm [Nonempty V] (inp : DegenerationInput V E)
    (hker : GreenKernelHyp inp) (s : E → ℝ) (A B : V) :
    laplacianGreenFun inp hker s A B = laplacianGreenFun inp hker s B A := by
  unfold laplacianGreenFun
  by_cases h : ∀ e, 0 < s e
  · rw [dif_pos h, dif_pos h]
    have hentry : greenMatrix inp s h hker A B = greenMatrix inp s h hker B A := by
      have hAB := congrFun (congrFun (greenMatrix_symmetric inp s h hker) A) B
      rw [Matrix.transpose_apply] at hAB
      exact hAB.symm
    rw [hentry]
  · rw [dif_neg h, dif_neg h]

theorem laplacianGreenFun_diag [Nonempty V] (inp : DegenerationInput V E)
    (hker : GreenKernelHyp inp) (s : E → ℝ) (A : V) :
    laplacianGreenFun inp hker s A A ≤ 0 := by
  unfold laplacianGreenFun
  by_cases h : ∀ e, 0 < s e
  · rw [dif_pos h]
    have hnn := greenMatrix_diag_nonneg inp s h hker A
    linarith
  · rw [dif_neg h]

theorem laplacianGreenFun_homog [Nonempty V] (inp : DegenerationInput V E)
    (hker : GreenKernelHyp inp) (c : ℝ) (hc : 0 < c) (s : E → ℝ) (A B : V) :
    laplacianGreenFun inp hker (fun e => c * s e) A B
      = c * laplacianGreenFun inp hker s A B := by
  unfold laplacianGreenFun
  by_cases h : ∀ e, 0 < s e
  · have hcpos : ∀ e, 0 < c * s e := fun e => mul_pos hc (h e)
    rw [dif_pos hcpos, dif_pos h, greenMatrix_homog inp s h hker c hc]
    simp only [smul_matrix_apply, smul_eq_mul, mul_neg]
  · have hnc : ¬ ∀ e, 0 < c * s e := by
      intro hall
      apply h
      intro e
      have hce := hall e
      rcases mul_pos_iff.mp hce with ⟨_, hs⟩ | ⟨hcneg, _⟩
      · exact hs
      · linarith
    rw [dif_neg hnc, dif_neg h, mul_zero]

/-- The graph Green data, constructed: the existence of `GraphGreenData`
is finite-dimensional linear algebra. The only input is the kernel
hypothesis (connectedness of the dual graph). In particular the paper's
minimum-principle consequence `g_Γ(A,A) ≤ 0` is PROVED, not assumed. -/
noncomputable def GraphGreenData.ofLaplacian [Nonempty V] (inp : DegenerationInput V E)
    (hker : GreenKernelHyp inp) : GraphGreenData inp where
  g := laplacianGreenFun inp hker
  g_symm := fun s A B => laplacianGreenFun_symm inp hker s A B
  g_diag := fun s A => laplacianGreenFun_diag inp hker s A
  g_homog := fun c hc s A B => laplacianGreenFun_homog inp hker c hc s A B

/-- The discrete Green PDE in the paper's sign: with `g_mat` the matrix of
`g_Γ`, `Δ(s) * g_mat = P − 1` (i.e. `Δ(s) g_Γ(−,A) = μ₀ − δ_A` for the
uniform vertex measure `μ₀ = 𝟙/n`). -/
theorem ofLaplacian_pde [Nonempty V] (inp : DegenerationInput V E)
    (hker : GreenKernelHyp inp) (s : E → ℝ) (hpos : ∀ e, 0 < s e) :
    graphLaplacian inp s * (Matrix.of fun A B => laplacianGreenFun inp hker s A B)
      = (avgProj : Matrix V V ℝ) - 1 := by
  have hmat : (Matrix.of fun A B => laplacianGreenFun inp hker s A B)
      = -(greenMatrix inp s hpos hker) := by
    funext A B
    show laplacianGreenFun inp hker s A B = (-(greenMatrix inp s hpos hker)) A B
    unfold laplacianGreenFun
    rw [dif_pos hpos, Matrix.neg_apply]
  rw [hmat, Matrix.mul_neg, greenMatrix_pde, neg_sub]

end ArithCoh.Faltings.Degenerating
