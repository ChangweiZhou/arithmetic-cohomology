module

public import RequestProject.Jorgenson.ForwardDeligneBottChernDet

/-!
# Deligne §5: `δ¹` of a short exact sequence; induced and quotient metrics

See `ForwardDeligneBottChernDet` for conventions. An exact sequence `0 → V' → V → V'' → 0`
in an adapted frame is `ℂ^ι ⊆ ℂ^{ι ⊕ κ} ↠ ℂ^κ`; a metric on `V` is
`G = [[A, B], [Bᴴ, D]]` (`fromBlocks A B Bᴴ D`, positive definite). The induced metric on `V'`
is `A`; the quotient metric on `V''` is the Schur complement `S = D − Bᴴ A⁻¹ B`.
-/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.DeligneBottChern

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `δ¹(g; g', g'') = log det g − log det g' − log det g''` (adapted frame). -/
def delta1Ext (G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (G' : Matrix ι ι ℂ) (G'' : Matrix κ κ ℂ) : ℝ :=
  logDet G - logDet G' - logDet G''

/-- The quotient metric (Schur complement). -/
def quotientMetric (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  D - Bᴴ * A⁻¹ * B

section Blocks

variable {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ} {D : Matrix κ κ ℂ}

/-- The quadratic form of `G` in block coordinates. -/
def gramForm (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ) (x : ι → ℂ)
    (y : κ → ℂ) : ℂ :=
  star (x ⊕ᵥ y) ᵥ* fromBlocks A B Bᴴ D ⬝ᵥ (x ⊕ᵥ y)

theorem isHermitian_A (hG : (fromBlocks A B Bᴴ D).PosDef) : A.IsHermitian := by
  have h := hG.1
  ext i j
  have := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  simpa using this

/-- The induced metric on `V'` is positive definite. -/
theorem posDef_induced (hG : (fromBlocks A B Bᴴ D).PosDef) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_A hG) fun x hx => ?_
  have hx' : (x ⊕ᵥ (0 : κ → ℂ)) ≠ 0 := by
    intro h; apply hx; funext i
    simpa using congrFun h (Sum.inl i)
  have := hG.dotProduct_mulVec_pos hx'
  rw [dotProduct_mulVec] at this ⊢
  simpa [Function.star_sumElim, vecMul_fromBlocks] using this

/-- **Pythagoras for the quotient metric** (Schur): for `v = (x, y)`,
`‖v‖²_g = ‖x + A⁻¹B y‖²_{g'} + yᴴ S y`. -/
theorem gramForm_eq (hG : (fromBlocks A B Bᴴ D).PosDef) (x : ι → ℂ) (y : κ → ℂ) :
    letI := (posDef_induced hG).isUnit.invertible
    gramForm A B D x y =
      star (x + (A⁻¹ * B) *ᵥ y) ᵥ* A ⬝ᵥ (x + (A⁻¹ * B) *ᵥ y) +
        star y ᵥ* quotientMetric A B D ⬝ᵥ y := by
  letI := (posDef_induced hG).isUnit.invertible
  exact schur_complement_eq₁₁ B D x y (isHermitian_A hG)

/-- The distinguished lift `(−A⁻¹B y, y)` of `y ∈ V''` is `g`-orthogonal to `V'`. -/
theorem quotientMetric_orthogonal (hG : (fromBlocks A B Bᴴ D).PosDef) (x : ι → ℂ)
    (y : κ → ℂ) :
    star (x ⊕ᵥ (0 : κ → ℂ)) ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ (-((A⁻¹ * B) *ᵥ y) ⊕ᵥ y)) = 0 := by
  have hA := (posDef_induced hG).isUnit
  have hAB : A *ᵥ ((A⁻¹ * B) *ᵥ y) = B *ᵥ y := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA),
      Matrix.one_mul]
  simp only [fromBlocks_mulVec, Function.star_sumElim, star_zero, sumElim_dotProduct_sumElim,
    zero_dotProduct, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg, hAB,
    neg_add_cancel, dotProduct_zero]

/-- The distinguished lift has squared length `yᴴ S y`. -/
theorem quotientMetric_lift_norm (hG : (fromBlocks A B Bᴴ D).PosDef) (y : κ → ℂ) :
    gramForm A B D (-((A⁻¹ * B) *ᵥ y)) y = star y ᵥ* quotientMetric A B D ⬝ᵥ y := by
  rw [gramForm_eq hG, neg_add_cancel]; simp

/-- **The Schur complement is the quotient metric**: every lift `(x, y)` of `y` is at least as
long as `yᴴ S y` (with equality for the orthogonal lift). -/
theorem quotientMetric_minimal (hG : (fromBlocks A B Bᴴ D).PosDef) (x : ι → ℂ) (y : κ → ℂ) :
    star y ᵥ* quotientMetric A B D ⬝ᵥ y ≤ gramForm A B D x y := by
  rw [gramForm_eq hG]
  apply le_add_of_nonneg_left
  rw [← dotProduct_mulVec]
  exact (posDef_induced hG).posSemidef.dotProduct_mulVec_nonneg _

/-- The quotient metric is positive definite. -/
theorem posDef_quotient (hG : (fromBlocks A B Bᴴ D).PosDef) :
    (quotientMetric A B D).PosDef := by
  have hA := isHermitian_A hG
  letI := (posDef_induced hG).isUnit.invertible
  refine PosDef.of_dotProduct_mulVec_pos ((IsHermitian.fromBlocks₁₁ B D hA).mp hG.1)
    fun y hy => ?_
  rw [dotProduct_mulVec, ← quotientMetric_lift_norm hG, gramForm,
    ← dotProduct_mulVec]
  apply hG.dotProduct_mulVec_pos
  intro h; apply hy; funext k
  simpa using congrFun h (Sum.inr k)

/-- `det g = det g' · det g''` for the induced and quotient metrics. -/
theorem det_induced_quotient (hG : (fromBlocks A B Bᴴ D).PosDef) :
    (fromBlocks A B Bᴴ D).det = A.det * (quotientMetric A B D).det := by
  letI := (posDef_induced hG).isUnit.invertible
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]; rfl

/-- **(5.3.2).** `δ¹(g; g', g'') = 0` when `g'` is induced by `g` and `g''` is the quotient
metric. -/
theorem delta1Ext_induced_quotient (hG : (fromBlocks A B Bᴴ D).PosDef) :
    delta1Ext (fromBlocks A B Bᴴ D) A (quotientMetric A B D) = 0 := by
  unfold delta1Ext logDet
  rw [det_induced_quotient hG,
    log_re_mul_of_pos (posDef_induced hG).det_pos (posDef_quotient hG).det_pos]
  ring

end Blocks

/-- **(5.2.6).** `δ(g' ⊕ g''; g', g'') = 0` (degree one). -/
theorem delta1Ext_split {G' : Matrix ι ι ℂ} {G'' : Matrix κ κ ℂ} (h1 : G'.PosDef)
    (h2 : G''.PosDef) : delta1Ext (fromBlocks G' 0 0 G'') G' G'' = 0 := by
  unfold delta1Ext; rw [logDet_directSum h1 h2]; ring

/-- **(5.2.4)** in degree one. -/
theorem delta1Ext_sub (G1 G2 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (G1' G2' : Matrix ι ι ℂ)
    (G1'' G2'' : Matrix κ κ ℂ) :
    delta1Ext G1 G1' G1'' - delta1Ext G2 G2' G2'' =
      delta1 G1 G2 - delta1 G1' G2' - delta1 G1'' G2'' := by
  unfold delta1Ext delta1; ring

/-- **(5.2.5)** in degree one, for `V = V₀ ⊃ V₁ ⊃ V₂ ⊃ V₃ = 0` with metrics `g(i,j)` on
`Vᵢ/Vⱼ` (frames adapted to the filtration; only the determinants enter). -/
theorem delta1Ext_filtration {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (g03 : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℂ)
    (g03' : Matrix (ι₁ ⊕ (ι₂ ⊕ ι₃)) (ι₁ ⊕ (ι₂ ⊕ ι₃)) ℂ)
    (hg : logDet g03' = logDet g03)
    (g02 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) (g13 : Matrix (ι₂ ⊕ ι₃) (ι₂ ⊕ ι₃) ℂ)
    (g01 : Matrix ι₁ ι₁ ℂ) (g12 : Matrix ι₂ ι₂ ℂ) (g23 : Matrix ι₃ ι₃ ℂ) :
    delta1Ext g03 g02 g23 + delta1Ext g02 g01 g12 =
      delta1Ext g03' g01 g13 + delta1Ext g13 g12 g23 := by
  unfold delta1Ext; rw [hg]; ring

/-- Change of frame: `log det (vᴴ M v) = log |det v|² + log det M`. -/
theorem logDet_conj {M : Matrix ι ι ℂ} (hM : M.PosDef) {v : Matrix ι ι ℂ} (hv : IsUnit v.det) :
    logDet (vᴴ * M * v) = Real.log (Complex.normSq v.det) + logDet M := by
  have hv0 : 0 < (Complex.normSq v.det : ℂ) :=
    Complex.zero_lt_real.mpr (Complex.normSq_pos.mpr hv.ne_zero)
  have e : (vᴴ * M * v).det = (Complex.normSq v.det : ℂ) * M.det := by
    rw [det_mul, det_mul, det_conjTranspose, Complex.normSq_eq_conj_mul_self]
    change star v.det * M.det * v.det = _
    rw [Complex.star_def]; ring
  rw [logDet, e, log_re_mul_of_pos hv0 hM.det_pos, Complex.ofReal_re]; rfl

/-- **Canonicity.** Under a change of adapted frame `P = [[P₁, X], [0, P₂]]` (which acts on
the Gram matrices of `V`, `V'`, `V''` by `Pᴴ G P`, `P₁ᴴ G' P₁`, `P₂ᴴ G'' P₂`), `δ¹(g; g', g'')`
is unchanged: the isomorphism `det V ≅ det V' ⊗ det V''` does not depend on the frame. -/
theorem delta1Ext_adapted_change {G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} {G' : Matrix ι ι ℂ}
    {G'' : Matrix κ κ ℂ} (hG : G.PosDef) (hG' : G'.PosDef) (hG'' : G''.PosDef)
    {P1 : Matrix ι ι ℂ} {P2 : Matrix κ κ ℂ} (X : Matrix ι κ ℂ) (h1 : IsUnit P1.det)
    (h2 : IsUnit P2.det) :
    delta1Ext ((fromBlocks P1 X 0 P2)ᴴ * G * fromBlocks P1 X 0 P2) (P1ᴴ * G' * P1)
        (P2ᴴ * G'' * P2) = delta1Ext G G' G'' := by
  have hP : (fromBlocks P1 X 0 P2).det = P1.det * P2.det := det_fromBlocks_zero₂₁ _ _ _
  have hPu : IsUnit (fromBlocks P1 X 0 P2).det := by rw [hP]; exact h1.mul h2
  unfold delta1Ext
  rw [logDet_conj hG hPu, logDet_conj hG' h1, logDet_conj hG'' h2, hP, Complex.normSq_mul,
    Real.log_mul (Complex.normSq_pos.mpr h1.ne_zero).ne'
      (Complex.normSq_pos.mpr h2.ne_zero).ne']
  ring

end ArithCoh.Jorgenson.DeligneBottChern
