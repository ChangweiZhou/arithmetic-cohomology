module

public import RequestProject.Jorgenson.ForwardDeligneBottChernCurve
public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Degree-two Bott–Chern transitivity for a flag, in the chart model

Concrete chart model of `ForwardDeligneBottChernCurve`: on a chart `z` of a fibre, a metrized
bundle in a holomorphic frame is its smooth Gram matrix; for a holomorphic subbundle `V' ⊂ V`
(adapted frame, Gram `[[A, B], [Bᴴ, D]]`) the second fundamental form is
`a = −∂̄(A⁻¹B)` (`secondFundamental`) and `δ²(V; V', V/V') = (1/2πi) Tr(α*α)` with
`Tr(α*α) = Tr(S⁻¹ aᴴ A a)`, `S = D − Bᴴ A⁻¹ B` the quotient metric (`delta2Coeff_eq`).

## Main result

`bc2Trace_flag` — **Bott–Chern transitivity in degree two, exactly (no exact correction).**
For a flag of holomorphic subbundles `0 ⊂ E₁ ⊂ E₂ ⊂ E` (holomorphic frame adapted to the flag,
Gram blocks `a b c / bᴴ d e / cᴴ eᴴ f` with indices `ι₁, ι₂, ι₃`) and `Q = E/E₁` with the
quotient metric and its subbundle `E₂/E₁`:

  `Tr(α*α)(E; E₂, E/E₂) + Tr(α*α)(E₂; E₁, E₂/E₁) = Tr(α*α)(E; E₁, Q) + Tr(α*α)(Q; E₂/E₁, E/E₂)`

pointwise on the chart. Hence the same identity holds for the forms
`δ² = (1/2πi) Tr(α*α)` (`delta2Coeff_flag`) and for the densities and their integrals
(`delta2Density_flag`, `bottChernExponent_flag`). This is the transitivity Deligne uses in
10.3/10.5 (`RankTwoQuotient.bottChern2_transitivity_F/_G`,
`ExactSeq.bottChern2_transitivity`): in degree two it holds on the nose, not only modulo
`∂`/`∂̄`-exact forms.

The computation (Deligne's `C^∞` orthogonal splitting `E = L₁ ⊕ L₂ ⊕ L₃`, in which `∂̄_E`
is upper triangular with off-diagonal blocks `β₁₂, β₁₃, β₂₃`, gives both sides as
`‖β₁₂‖² + ‖β₁₃‖² + ‖β₂₃‖²`) is carried out in holomorphic frames:
* `inv_mul_fromRows_flag` — the `g`-orthogonal lift of `E/E₂` is computed through `Q`:
  `A₁₂⁻¹ (c; e) = (a⁻¹c − a⁻¹b P, P)`, `P = s₂₂⁻¹ s₂₃` (`s = ` Schur complement of `a`);
* `quotientMetric_flag` — the quotient metric of `E/E₂` is that of `(E/E₁)/(E₂/E₁)`;
* `quotientMetric_fromCols` — the quotient metric of `Q = E/E₁` has blocks `s₂₂, s₂₃, s₃₃`;
* `quadForm_fromRows` / `trace_inv_quadForm_fromCols` — the two Schur decompositions of the
  Hilbert–Schmidt norm `Tr(S⁻¹ xᴴ A x)` (target and source side);
* `mdbar_mul` — the Leibniz rule for the entrywise `∂̄` of matrix functions (the
  non-holomorphic factor `P` produces the cancelling terms).

Regularity: the Gram blocks are real-differentiable at the point (`MDiffAt ℝ`); entries of
inverses are then differentiable (`MDiffAt.inv`, via the adjugate).

Also: `trace_alphaStarAlpha_frame_change` / `bc2Trace_frame_change` — the density does not
depend on the holomorphic adapted frame (used for the 10.6 symmetry argument).
-/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder
open ArithCoh.Archimedean

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.DeligneBottChern

/-! ### Linearity of `localDbar` -/

theorem localDbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    localDbar (fun w => f w + g w) z = localDbar f z + localDbar g z := by
  unfold localDbar; rw [fderiv_fun_add hf hg, map_add]

theorem localDbar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    localDbar (fun w => f w - g w) z = localDbar f z - localDbar g z := by
  unfold localDbar; rw [fderiv_fun_sub hf hg, map_sub]

theorem localDbar_neg (f : ℂ → ℂ) (z : ℂ) :
    localDbar (fun w => -f w) z = -localDbar f z := by
  unfold localDbar; rw [fderiv_fun_neg, map_neg]

theorem localDbar_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    localDbar (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, localDbar (f i) z := by
  unfold localDbar; rw [fderiv_fun_sum hf, map_sum]

theorem localDbar_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : localDbar f z = 0 :=
  localDbar_of_hasDerivAt hf.hasDerivAt

/-! ### Entrywise `∂̄` and differentiability of matrix functions -/

section MatrixDbar

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]
  [DecidableEq p]

/-- Entrywise anti-holomorphic derivative `∂̄` of a matrix-valued function on a chart. -/
def mdbar (P : ℂ → Matrix m n ℂ) (z : ℂ) : Matrix m n ℂ :=
  Matrix.of fun i k => localDbar (fun w => P w i k) z

/-- Entrywise `𝕜`-differentiability at a point (`𝕜 = ℝ`: smooth data; `𝕜 = ℂ`: holomorphic). -/
def MDiffAt (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (P : ℂ → Matrix m n ℂ) (z : ℂ) : Prop :=
  ∀ i k, DifferentiableAt 𝕜 (fun w => P w i k) z

theorem secondFundamental_eq_neg_mdbar {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : ℂ → Matrix ι ι ℂ) (B : ℂ → Matrix ι κ ℂ) (z : ℂ) :
    secondFundamental A B z = -mdbar (fun w => (A w)⁻¹ * B w) z := by
  ext i k; simp [secondFundamental, mdbar]

theorem mdbar_congr {P Q : ℂ → Matrix m n ℂ} (h : ∀ w, P w = Q w) (z : ℂ) :
    mdbar P z = mdbar Q z := by
  rw [show P = Q from funext h]

theorem mdbar_add {P Q : ℂ → Matrix m n ℂ} {z : ℂ} (hP : MDiffAt ℝ P z) (hQ : MDiffAt ℝ Q z) :
    mdbar (fun w => P w + Q w) z = mdbar P z + mdbar Q z := by
  ext i k; simp only [mdbar, of_apply, add_apply]; exact localDbar_add (hP i k) (hQ i k)

theorem mdbar_sub {P Q : ℂ → Matrix m n ℂ} {z : ℂ} (hP : MDiffAt ℝ P z) (hQ : MDiffAt ℝ Q z) :
    mdbar (fun w => P w - Q w) z = mdbar P z - mdbar Q z := by
  ext i k; simp only [mdbar, of_apply, sub_apply]; exact localDbar_sub (hP i k) (hQ i k)

/-- **Leibniz rule** for the entrywise `∂̄`. -/
theorem mdbar_mul {P : ℂ → Matrix m n ℂ} {Q : ℂ → Matrix n p ℂ} {z : ℂ} (hP : MDiffAt ℝ P z)
    (hQ : MDiffAt ℝ Q z) :
    mdbar (fun w => P w * Q w) z = mdbar P z * Q z + P z * mdbar Q z := by
  ext i k
  simp only [mdbar, of_apply, mul_apply, add_apply]
  rw [localDbar_sum (f := fun j w => P w i j * Q w j k) Finset.univ
    (fun j _ => (hP i j).mul (hQ j k)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => localDbar_mul (hP i j) (hQ j k)

/-- `∂̄` of a holomorphic matrix function vanishes. -/
theorem mdbar_holomorphic {P : ℂ → Matrix m n ℂ} {z : ℂ} (hP : MDiffAt ℂ P z) :
    mdbar P z = 0 := by
  ext i k; exact localDbar_of_differentiableAt_complex (hP i k)

theorem mdbar_fromRows {m₁ m₂ : Type*} (P : ℂ → Matrix m₁ n ℂ) (Q : ℂ → Matrix m₂ n ℂ) (z : ℂ) :
    mdbar (fun w => fromRows (P w) (Q w)) z = fromRows (mdbar P z) (mdbar Q z) := by
  ext (i | i) k <;> rfl

theorem mdbar_fromCols {n₁ n₂ : Type*} (P : ℂ → Matrix m n₁ ℂ) (Q : ℂ → Matrix m n₂ ℂ) (z : ℂ) :
    mdbar (fun w => fromCols (P w) (Q w)) z = fromCols (mdbar P z) (mdbar Q z) := by
  ext i (k | k) <;> rfl

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

theorem MDiffAt.const (M : Matrix m n ℂ) (z : ℂ) : MDiffAt 𝕜 (fun _ => M) z :=
  fun _ _ => differentiableAt_const _

theorem MDiffAt.add {P Q : ℂ → Matrix m n ℂ} {z : ℂ} (hP : MDiffAt 𝕜 P z) (hQ : MDiffAt 𝕜 Q z) :
    MDiffAt 𝕜 (fun w => P w + Q w) z := fun i k => by
  simpa using (hP i k).add (hQ i k)

theorem MDiffAt.sub {P Q : ℂ → Matrix m n ℂ} {z : ℂ} (hP : MDiffAt 𝕜 P z) (hQ : MDiffAt 𝕜 Q z) :
    MDiffAt 𝕜 (fun w => P w - Q w) z := fun i k => by
  simpa using (hP i k).sub (hQ i k)

theorem MDiffAt.neg {P : ℂ → Matrix m n ℂ} {z : ℂ} (hP : MDiffAt 𝕜 P z) :
    MDiffAt 𝕜 (fun w => -P w) z := fun i k => by
  simpa using (hP i k).neg

theorem MDiffAt.mul {P : ℂ → Matrix m n ℂ} {Q : ℂ → Matrix n p ℂ} {z : ℂ} (hP : MDiffAt 𝕜 P z)
    (hQ : MDiffAt 𝕜 Q z) : MDiffAt 𝕜 (fun w => P w * Q w) z := fun i k => by
  simp only [mul_apply]
  exact DifferentiableAt.fun_sum fun j _ => (hP i j).mul (hQ j k)

theorem MDiffAt.conjTranspose {P : ℂ → Matrix m n ℂ} {z : ℂ} (hP : MDiffAt ℝ P z) :
    MDiffAt ℝ (fun w => (P w)ᴴ) z := fun i k => by
  simpa using (hP k i).star

theorem MDiffAt.fromRows {m₁ m₂ : Type*} {P : ℂ → Matrix m₁ n ℂ} {Q : ℂ → Matrix m₂ n ℂ} {z : ℂ}
    (hP : MDiffAt 𝕜 P z) (hQ : MDiffAt 𝕜 Q z) : MDiffAt 𝕜 (fun w => fromRows (P w) (Q w)) z
  | Sum.inl i, k => hP i k
  | Sum.inr i, k => hQ i k

theorem MDiffAt.fromCols {n₁ n₂ : Type*} {P : ℂ → Matrix m n₁ ℂ} {Q : ℂ → Matrix m n₂ ℂ} {z : ℂ}
    (hP : MDiffAt 𝕜 P z) (hQ : MDiffAt 𝕜 Q z) : MDiffAt 𝕜 (fun w => fromCols (P w) (Q w)) z
  | i, Sum.inl k => hP i k
  | i, Sum.inr k => hQ i k

theorem MDiffAt.fromBlocks {m₁ m₂ n₁ n₂ : Type*} {A : ℂ → Matrix m₁ n₁ ℂ}
    {B : ℂ → Matrix m₁ n₂ ℂ} {C : ℂ → Matrix m₂ n₁ ℂ} {D : ℂ → Matrix m₂ n₂ ℂ} {z : ℂ}
    (hA : MDiffAt 𝕜 A z) (hB : MDiffAt 𝕜 B z) (hC : MDiffAt 𝕜 C z) (hD : MDiffAt 𝕜 D z) :
    MDiffAt 𝕜 (fun w => Matrix.fromBlocks (A w) (B w) (C w) (D w)) z
  | Sum.inl i, Sum.inl k => hA i k
  | Sum.inl i, Sum.inr k => hB i k
  | Sum.inr i, Sum.inl k => hC i k
  | Sum.inr i, Sum.inr k => hD i k

theorem MDiffAt.det {P : ℂ → Matrix m m ℂ} {z : ℂ} (hP : MDiffAt 𝕜 P z) :
    DifferentiableAt 𝕜 (fun w => (P w).det) z := by
  simp only [Matrix.det_apply]
  have h := hP
  unfold MDiffAt at h
  fun_prop

/-- Entries of the inverse of a differentiable invertible matrix function are differentiable
(Cramer: `M⁻¹ = (det M)⁻¹ • adj M`). -/
theorem MDiffAt.inv {P : ℂ → Matrix m m ℂ} {z : ℂ} (hP : MDiffAt 𝕜 P z)
    (hdet : (P z).det ≠ 0) : MDiffAt 𝕜 (fun w => (P w)⁻¹) z := fun i k => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', smul_apply, smul_eq_mul, adjugate_apply]
  refine (hP.det.inv hdet).mul ?_
  refine MDiffAt.det (P := fun w => (P w).updateRow k (Pi.single i 1)) ?_
  intro a b
  simp only [updateRow_apply]
  by_cases h : a = k
  · simp only [h, if_true]; exact differentiableAt_const _
  · simp only [h, if_false]; exact hP a b

end MatrixDbar

/-! ### Pointwise block algebra -/

section Algebra

variable {ι₁ ι₂ ι₃ κ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃] [Fintype κ] [DecidableEq κ]

theorem trace_fromBlocks' {l n : Type*} [Fintype l] [Fintype n] (A : Matrix l l ℂ)
    (B : Matrix l n ℂ) (C : Matrix n l ℂ) (D : Matrix n n ℂ) :
    trace (Matrix.fromBlocks A B C D) = trace A + trace D := by
  simp [trace, Fintype.sum_sum_type]

theorem isUnit_det_of_posDef' {k : Type*} [Fintype k] [DecidableEq k] {M : Matrix k k ℂ}
    (h : M.PosDef) : IsUnit M.det := (isUnit_iff_isUnit_det _).mp h.isUnit

/-- The `g`-orthogonal lift of `E/E₂` through `Q = E/E₁`:
`[[a, b], [bᴴ, d]]⁻¹ (c; e) = (a⁻¹c − a⁻¹b P; P)`, `P = s₂₂⁻¹ s₂₃`. -/
theorem inv_mul_fromRows_flag {a : Matrix ι₁ ι₁ ℂ} {b : Matrix ι₁ ι₂ ℂ} {c : Matrix ι₁ ι₃ ℂ}
    {d : Matrix ι₂ ι₂ ℂ} {e : Matrix ι₂ ι₃ ℂ} (ha : IsUnit a.det)
    (hs : IsUnit (quotientMetric a b d).det) (hA : IsUnit (Matrix.fromBlocks a b bᴴ d).det) :
    (Matrix.fromBlocks a b bᴴ d)⁻¹ * fromRows c e =
      fromRows (a⁻¹ * c - a⁻¹ * b * ((quotientMetric a b d)⁻¹ * (e - bᴴ * a⁻¹ * c)))
        ((quotientMetric a b d)⁻¹ * (e - bᴴ * a⁻¹ * c)) := by
  set s := quotientMetric a b d
  set P := s⁻¹ * (e - bᴴ * a⁻¹ * c)
  have hsP : s * P = e - bᴴ * a⁻¹ * c := mul_nonsing_inv_cancel_left _ _ hs
  have key : Matrix.fromBlocks a b bᴴ d * fromRows (a⁻¹ * c - a⁻¹ * b * P) P = fromRows c e := by
    rw [fromBlocks_mul_fromRows]
    congr 1
    · rw [Matrix.mul_sub, Matrix.mul_assoc a⁻¹ b P, mul_nonsing_inv_cancel_left _ _ ha,
        mul_nonsing_inv_cancel_left _ _ ha, sub_add_cancel]
    · have e1 : bᴴ * (a⁻¹ * c - a⁻¹ * b * P) + d * P = bᴴ * a⁻¹ * c + s * P := by
        simp only [s, quotientMetric, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      rw [e1, hsP]; abel
  rw [← key, nonsing_inv_mul_cancel_left _ _ hA]

/-- The quotient metric of `E/E₂` equals that of `(E/E₁)/(E₂/E₁)`. -/
theorem quotientMetric_flag {a : Matrix ι₁ ι₁ ℂ} {b : Matrix ι₁ ι₂ ℂ} {c : Matrix ι₁ ι₃ ℂ}
    {d : Matrix ι₂ ι₂ ℂ} {e : Matrix ι₂ ι₃ ℂ} {f : Matrix ι₃ ι₃ ℂ} (haH : a.IsHermitian)
    (ha : IsUnit a.det) (hs : IsUnit (quotientMetric a b d).det)
    (hA : IsUnit (Matrix.fromBlocks a b bᴴ d).det) :
    quotientMetric (Matrix.fromBlocks a b bᴴ d) (fromRows c e) f =
      quotientMetric (quotientMetric a b d) (e - bᴴ * a⁻¹ * c) (f - cᴴ * a⁻¹ * c) := by
  have hinv : (a⁻¹)ᴴ = a⁻¹ := haH.inv
  have key := inv_mul_fromRows_flag (c := c) (e := e) ha hs hA
  set s := quotientMetric a b d
  show f - (fromRows c e)ᴴ * (Matrix.fromBlocks a b bᴴ d)⁻¹ * fromRows c e =
    (f - cᴴ * a⁻¹ * c) - (e - bᴴ * a⁻¹ * c)ᴴ * s⁻¹ * (e - bᴴ * a⁻¹ * c)
  rw [Matrix.mul_assoc (fromRows c e)ᴴ, key,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hinv,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- The quotient metric on `Q = E/E₁` in the frame `(e₂, e₃)`. -/
theorem quotientMetric_fromCols {a : Matrix ι₁ ι₁ ℂ} {b : Matrix ι₁ ι₂ ℂ} {c : Matrix ι₁ ι₃ ℂ}
    {d : Matrix ι₂ ι₂ ℂ} {e : Matrix ι₂ ι₃ ℂ} {f : Matrix ι₃ ι₃ ℂ} (haH : a.IsHermitian) :
    quotientMetric a (fromCols b c) (Matrix.fromBlocks d e eᴴ f) =
      Matrix.fromBlocks (quotientMetric a b d) (e - bᴴ * a⁻¹ * c) (e - bᴴ * a⁻¹ * c)ᴴ
        (f - cᴴ * a⁻¹ * c) := by
  have hinv : (a⁻¹)ᴴ = a⁻¹ := haH.inv
  unfold quotientMetric
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hinv]
  ext (i | i) (j | j) <;> simp [Matrix.mul_assoc]

/-- **Target-side Schur decomposition** of `xᴴ A x` for `A = [[a, b], [bᴴ, d]]`,
`x = (u; v)`: `(u + a⁻¹b v)ᴴ a (u + a⁻¹b v) + vᴴ s v`. -/
theorem quadForm_fromRows {a : Matrix ι₁ ι₁ ℂ} {b : Matrix ι₁ ι₂ ℂ} {d : Matrix ι₂ ι₂ ℂ}
    (haH : a.IsHermitian) (ha : IsUnit a.det) (u : Matrix ι₁ κ ℂ) (v : Matrix ι₂ κ ℂ) :
    (fromRows u v)ᴴ * Matrix.fromBlocks a b bᴴ d * fromRows u v =
      (u + a⁻¹ * b * v)ᴴ * a * (u + a⁻¹ * b * v) + vᴴ * quotientMetric a b d * v := by
  have hinv : (a⁻¹)ᴴ = a⁻¹ := haH.inv
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [quotientMetric, conjTranspose_add, conjTranspose_mul,
    hinv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ha, nonsing_inv_mul_cancel_left _ _ ha]
  abel

/-- **Source-side Schur decomposition.** For the metric `S = [[s, t], [tᴴ, r]]` on the source
`ι₂ ⊕ ι₃` and `x = (x₁ x₂)`, with `P = s⁻¹ t` and `S₃ = r − tᴴ P`:
`Tr(S⁻¹ xᴴ A x) = Tr(s⁻¹ x₁ᴴ A x₁) + Tr(S₃⁻¹ (x₂ − x₁P)ᴴ A (x₂ − x₁P))`. -/
theorem trace_inv_quadForm_fromCols {s : Matrix ι₂ ι₂ ℂ} {t : Matrix ι₂ ι₃ ℂ}
    {r : Matrix ι₃ ι₃ ℂ} (hsH : s.IsHermitian) (hs : IsUnit s.det)
    (hS : IsUnit (r - tᴴ * (s⁻¹ * t)).det) (A : Matrix κ κ ℂ) (x₁ : Matrix κ ι₂ ℂ)
    (x₂ : Matrix κ ι₃ ℂ) :
    trace ((Matrix.fromBlocks s t tᴴ r)⁻¹ * (fromCols x₁ x₂)ᴴ * A * fromCols x₁ x₂) =
      trace (s⁻¹ * x₁ᴴ * A * x₁) +
        trace ((r - tᴴ * (s⁻¹ * t))⁻¹ * (x₂ - x₁ * (s⁻¹ * t))ᴴ * A * (x₂ - x₁ * (s⁻¹ * t))) := by
  set P := s⁻¹ * t
  set S₃ := r - tᴴ * P
  have hinv : (s⁻¹)ᴴ = s⁻¹ := hsH.inv
  have hsP : s * P = t := mul_nonsing_inv_cancel_left _ _ hs
  set Linv : Matrix (ι₂ ⊕ ι₃) (ι₂ ⊕ ι₃) ℂ := Matrix.fromBlocks 1 (-P) 0 1
  set Dinv : Matrix (ι₂ ⊕ ι₃) (ι₂ ⊕ ι₃) ℂ := Matrix.fromBlocks s⁻¹ 0 0 S₃⁻¹
  have h1 : Matrix.fromBlocks s t tᴴ r * Linv = Matrix.fromBlocks s 0 tᴴ S₃ := by
    simp only [Linv, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_neg, hsP, neg_add_cancel]
    congr 1; simp only [S₃]; abel
  have h2 : Matrix.fromBlocks s 0 tᴴ S₃ * Dinv = Matrix.fromBlocks 1 0 (tᴴ * s⁻¹) 1 := by
    simp only [Dinv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      mul_nonsing_inv _ hs, mul_nonsing_inv _ hS]
  have h3 : Matrix.fromBlocks 1 0 (tᴴ * s⁻¹) 1 * Linvᴴ = 1 := by
    simp only [Linv, P, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_one,
      conjTranspose_zero, conjTranspose_neg, conjTranspose_mul, hinv, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, add_neg_cancel,
      fromBlocks_one]
  have hN : (Matrix.fromBlocks s t tᴴ r)⁻¹ = Linv * Dinv * Linvᴴ := by
    apply inv_eq_right_inv
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h2, h3]
  have hx : fromCols x₁ x₂ * Linv = fromCols x₁ (x₂ - x₁ * P) := by
    simp only [Linv, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_neg]
    congr 1; abel
  rw [hN]
  calc trace (Linv * Dinv * Linvᴴ * (fromCols x₁ x₂)ᴴ * A * fromCols x₁ x₂)
      = trace (Dinv * ((fromCols x₁ x₂ * Linv)ᴴ * A * (fromCols x₁ x₂ * Linv))) := by
        rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc, trace_mul_comm Linv]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hx, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
          fromRows_mul_fromCols, fromBlocks_multiply, trace_fromBlocks']
        simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]

end Algebra

/-! ### The flag identity -/

section Flag

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

/-- `Tr(α*α) = Tr(S⁻¹ aᴴ A a)` at `z` for the subbundle with Gram blocks `A, B, D` (so that
`δ² = (1/2πi)·bc2Trace`, `delta2Coeff_eq`). -/
def bc2Trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : ℂ → Matrix ι ι ℂ) (B : ℂ → Matrix ι κ ℂ) (D : ℂ → Matrix κ κ ℂ) (z : ℂ) : ℂ :=
  trace (alphaStarAlpha (A z) (quotientMetric (A z) (B z) (D z)) (secondFundamental A B z))

/-- The Gram data of a flag `0 ⊂ E₁ ⊂ E₂ ⊂ E` in a holomorphic adapted frame
(`a = g(e₁,e₁)`, `b = g(e₁,e₂)`, `c = g(e₁,e₃)`, `d = g(e₂,e₂)`, `e = g(e₂,e₃)`,
`f = g(e₃,e₃)`, as smooth functions on the chart). -/
structure FlagGram (ι₁ ι₂ ι₃ : Type*) where
  a : ℂ → Matrix ι₁ ι₁ ℂ
  b : ℂ → Matrix ι₁ ι₂ ℂ
  c : ℂ → Matrix ι₁ ι₃ ℂ
  d : ℂ → Matrix ι₂ ι₂ ℂ
  e : ℂ → Matrix ι₂ ι₃ ℂ
  f : ℂ → Matrix ι₃ ι₃ ℂ

namespace FlagGram

variable (G : FlagGram ι₁ ι₂ ι₃)

/-- Gram matrix of `E₂`. -/
def A₁₂ (w : ℂ) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks (G.a w) (G.b w) (G.b w)ᴴ (G.d w)
/-- Cross block of `E₂ ⊂ E`. -/
def B₃ (w : ℂ) : Matrix (ι₁ ⊕ ι₂) ι₃ ℂ := fromRows (G.c w) (G.e w)
/-- Cross block of `E₁ ⊂ E`. -/
def Brow (w : ℂ) : Matrix ι₁ (ι₂ ⊕ ι₃) ℂ := fromCols (G.b w) (G.c w)
/-- Gram block of the frame `(e₂, e₃)`. -/
def D₂₃ (w : ℂ) : Matrix (ι₂ ⊕ ι₃) (ι₂ ⊕ ι₃) ℂ := Matrix.fromBlocks (G.d w) (G.e w) (G.e w)ᴴ (G.f w)
/-- The full Gram matrix of `E` (frame `(e₁, e₂), e₃`). -/
def gram (w : ℂ) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℂ :=
  Matrix.fromBlocks (G.A₁₂ w) (G.B₃ w) (G.B₃ w)ᴴ (G.f w)
/-- Quotient metric on `E₂/E₁`. -/
def s₂₂ (w : ℂ) : Matrix ι₂ ι₂ ℂ := quotientMetric (G.a w) (G.b w) (G.d w)
/-- Off-diagonal block of the quotient metric on `Q = E/E₁`. -/
def s₂₃ (w : ℂ) : Matrix ι₂ ι₃ ℂ := G.e w - (G.b w)ᴴ * (G.a w)⁻¹ * G.c w
/-- Last diagonal block of the quotient metric on `Q`. -/
def s₃₃ (w : ℂ) : Matrix ι₃ ι₃ ℂ := G.f w - (G.c w)ᴴ * (G.a w)⁻¹ * G.c w

/-- `Tr(α*α)(E; E₂, E/E₂)`. -/
def trTop (z : ℂ) : ℂ := bc2Trace G.A₁₂ G.B₃ G.f z
/-- `Tr(α*α)(E₂; E₁, E₂/E₁)`. -/
def trBottom (z : ℂ) : ℂ := bc2Trace G.a G.b G.d z
/-- `Tr(α*α)(E; E₁, E/E₁)`. -/
def trSub (z : ℂ) : ℂ := bc2Trace G.a G.Brow G.D₂₃ z
/-- `Tr(α*α)(Q; E₂/E₁, E/E₂)` for `Q = E/E₁` with the quotient metric. -/
def trQuot (z : ℂ) : ℂ := bc2Trace G.s₂₂ G.s₂₃ G.s₃₃ z

/-- `quotientMetric (D₂₃)` of `Q` is the block matrix of `s₂₂, s₂₃, s₃₃`. -/
theorem quotientMetric_Q {w : ℂ} (haH : (G.a w).IsHermitian) :
    quotientMetric (G.a w) (G.Brow w) (G.D₂₃ w) =
      Matrix.fromBlocks (G.s₂₂ w) (G.s₂₃ w) (G.s₂₃ w)ᴴ (G.s₃₃ w) :=
  quotientMetric_fromCols haH

/-- **Degree-two Bott–Chern transitivity for a flag (exact, pointwise).**
`Tr(α*α)(E;E₂,E/E₂) + Tr(α*α)(E₂;E₁,E₂/E₁) = Tr(α*α)(E;E₁,Q) + Tr(α*α)(Q;E₂/E₁,E/E₂)`. -/
theorem bc2Trace_flag (hG : ∀ w, (G.gram w).PosDef) {z : ℂ} (ha : MDiffAt ℝ G.a z)
    (hb : MDiffAt ℝ G.b z) (hc : MDiffAt ℝ G.c z) (hd : MDiffAt ℝ G.d z)
    (he : MDiffAt ℝ G.e z) :
    G.trTop z + G.trBottom z = G.trSub z + G.trQuot z := by
  -- positivity and invertibility at every point
  have hA₁₂ : ∀ w, (G.A₁₂ w).PosDef := fun w => posDef_induced (hG w)
  have hapd : ∀ w, (G.a w).PosDef := fun w => posDef_induced (hA₁₂ w)
  have hspd : ∀ w, (G.s₂₂ w).PosDef := fun w => posDef_quotient (hA₁₂ w)
  have hS3pd : ∀ w, (quotientMetric (G.A₁₂ w) (G.B₃ w) (G.f w)).PosDef :=
    fun w => posDef_quotient (hG w)
  have haH : ∀ w, (G.a w).IsHermitian := fun w => (hapd w).1
  have hsH : ∀ w, (G.s₂₂ w).IsHermitian := fun w => (hspd w).1
  -- the three basic functions
  set p₁₂ : ℂ → Matrix ι₁ ι₂ ℂ := fun w => (G.a w)⁻¹ * G.b w with hp₁₂
  set p₁₃ : ℂ → Matrix ι₁ ι₃ ℂ := fun w => (G.a w)⁻¹ * G.c w with hp₁₃
  set P : ℂ → Matrix ι₂ ι₃ ℂ := fun w => (G.s₂₂ w)⁻¹ * G.s₂₃ w with hP
  -- regularity at `z`
  have hainv : MDiffAt ℝ (fun w => (G.a w)⁻¹) z := ha.inv (isUnit_det_of_posDef' (hapd z)).ne_zero
  have dp₁₂ : MDiffAt ℝ p₁₂ z := hainv.mul hb
  have dp₁₃ : MDiffAt ℝ p₁₃ z := hainv.mul hc
  have ds₂₂ : MDiffAt ℝ G.s₂₂ z := hd.sub ((hb.conjTranspose.mul hainv).mul hb)
  have ds₂₃ : MDiffAt ℝ G.s₂₃ z := he.sub ((hb.conjTranspose.mul hainv).mul hc)
  have dP : MDiffAt ℝ P z := (ds₂₂.inv (isUnit_det_of_posDef' (hspd z)).ne_zero).mul ds₂₃
  -- the lift identity at every point, and `∂̄` of the second fundamental forms
  have hlift : ∀ w, (G.A₁₂ w)⁻¹ * G.B₃ w = fromRows (p₁₃ w - p₁₂ w * P w) (P w) := fun w => by
    have := inv_mul_fromRows_flag (c := G.c w) (e := G.e w) (isUnit_det_of_posDef' (hapd w)) (isUnit_det_of_posDef' (hspd w))
      (isUnit_det_of_posDef' (hA₁₂ w))
    simpa [A₁₂, B₃, s₂₂, s₂₃, Matrix.mul_assoc, p₁₂, p₁₃, P] using this
  have hαtop : secondFundamental G.A₁₂ G.B₃ z =
      fromRows (-(mdbar p₁₃ z - (mdbar p₁₂ z * P z + p₁₂ z * mdbar P z))) (-mdbar P z) := by
    rw [secondFundamental_eq_neg_mdbar, mdbar_congr hlift,
      mdbar_fromRows (fun w => p₁₃ w - p₁₂ w * P w) P, mdbar_sub dp₁₃ (dp₁₂.mul dP),
      mdbar_mul dp₁₂ dP]
    ext (i | i) k <;> rfl
  have hαsub : secondFundamental G.a G.Brow z = fromCols (-mdbar p₁₂ z) (-mdbar p₁₃ z) := by
    rw [secondFundamental_eq_neg_mdbar,
      mdbar_congr (Q := fun w => fromCols (p₁₂ w) (p₁₃ w)) (fun w => by
        simp [Brow, Matrix.mul_fromCols, p₁₂, p₁₃]),
      mdbar_fromCols]
    ext i (k | k) <;> rfl
  have hαbot : secondFundamental G.a G.b z = -mdbar p₁₂ z := secondFundamental_eq_neg_mdbar _ _ _
  have hαQ : secondFundamental G.s₂₂ G.s₂₃ z = -mdbar P z := secondFundamental_eq_neg_mdbar _ _ _
  -- the quotient metric of `E/E₂`
  have hS3 : quotientMetric (G.A₁₂ z) (G.B₃ z) (G.f z) =
      quotientMetric (G.s₂₂ z) (G.s₂₃ z) (G.s₃₃ z) :=
    quotientMetric_flag (haH z) (isUnit_det_of_posDef' (hapd z)) (isUnit_det_of_posDef' (hspd z)) (isUnit_det_of_posDef' (hA₁₂ z))
  have hS3' : quotientMetric (G.s₂₂ z) (G.s₂₃ z) (G.s₃₃ z) =
      G.s₃₃ z - (G.s₂₃ z)ᴴ * ((G.s₂₂ z)⁻¹ * G.s₂₃ z) := by
    simp [quotientMetric, Matrix.mul_assoc]
  have hS3u : IsUnit (G.s₃₃ z - (G.s₂₃ z)ᴴ * ((G.s₂₂ z)⁻¹ * G.s₂₃ z)).det := by
    rw [← hS3', ← hS3]; exact isUnit_det_of_posDef' (hS3pd z)
  -- the four traces
  set X := mdbar p₁₂ z
  set Y := mdbar p₁₃ z
  set V := mdbar P z
  set cc : Matrix ι₁ ι₃ ℂ := -Y + X * P z
  have hTop : G.trTop z =
      trace ((G.s₃₃ z - (G.s₂₃ z)ᴴ * ((G.s₂₂ z)⁻¹ * G.s₂₃ z))⁻¹ * (ccᴴ * G.a z * cc)) +
      trace ((G.s₃₃ z - (G.s₂₃ z)ᴴ * ((G.s₂₂ z)⁻¹ * G.s₂₃ z))⁻¹ *
        ((-V)ᴴ * G.s₂₂ z * -V)) := by
    rw [trTop, bc2Trace, hαtop, hS3, hS3', alphaStarAlpha, Matrix.mul_assoc _ _ (G.A₁₂ z),
      Matrix.mul_assoc, A₁₂, quadForm_fromRows (haH z) (isUnit_det_of_posDef' (hapd z)), Matrix.mul_add,
      trace_add]
    have hu : -(Y - (X * P z + p₁₂ z * V)) + (G.a z)⁻¹ * G.b z * -V = cc := by
      simp only [cc, p₁₂, Matrix.mul_neg, Matrix.mul_assoc]; abel
    rw [hu]; rfl
  have hSub : G.trSub z = trace ((G.s₂₂ z)⁻¹ * (-X)ᴴ * G.a z * -X) +
      trace ((G.s₃₃ z - (G.s₂₃ z)ᴴ * ((G.s₂₂ z)⁻¹ * G.s₂₃ z))⁻¹ * ccᴴ * G.a z * cc) := by
    rw [trSub, bc2Trace, hαsub, G.quotientMetric_Q (haH z), alphaStarAlpha,
      trace_inv_quadForm_fromCols (hsH z) (isUnit_det_of_posDef' (hspd z)) hS3u]
    have hc' : -Y - -X * ((G.s₂₂ z)⁻¹ * G.s₂₃ z) = cc := by
      simp only [cc, P, Matrix.neg_mul]; abel
    rw [hc']
  have hBot : G.trBottom z = trace ((G.s₂₂ z)⁻¹ * (-X)ᴴ * G.a z * -X) := by
    rw [trBottom, bc2Trace, hαbot]; rfl
  have hQ : G.trQuot z = trace ((G.s₃₃ z - (G.s₂₃ z)ᴴ * ((G.s₂₂ z)⁻¹ * G.s₂₃ z))⁻¹ *
      (-V)ᴴ * G.s₂₂ z * -V) := by
    rw [trQuot, bc2Trace, hαQ, hS3', alphaStarAlpha]
  rw [hTop, hSub, hBot, hQ]
  simp only [Matrix.mul_assoc]
  ring

end FlagGram

end Flag

end ArithCoh.Jorgenson.DeligneBottChern
