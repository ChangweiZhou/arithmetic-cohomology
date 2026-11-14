module

public import RequestProject.Jorgenson.ForwardDeligneIC2Analytic

/-!
# Deligne §10: frame compatibility of the chart Bott–Chern forms, and 10.6 near `D`

Continuation of `ForwardDeligneIC2Analytic`.

## Germ-level frame independence
* `bc2Trace_frame_change_eventually` — `bc2Trace_frame_change` with all hypotheses only near
  the point (the density at `z` only sees germs).
* `conjTranspose_fromBlocks_mul_fromBlocks` — the blocks of `Pᴴ G P` for an adapted change
  `P = [[P₁, X], [0, P₂]]`.
* `bc2Trace_eq_of_change` — **the master statement**: if near `z` the Gram matrix in one
  holomorphic adapted frame is `Pᴴ G P` for the Gram matrix `G` in another one (`G` Hermitian,
  `P` holomorphic block upper triangular), the densities `Tr(α*α)` agree at `z`.
* `bc2Trace_reindex` — invariance under relabelling the quotient frame.

## 1. Frame compatibility (`hext` and the `ext m` identifications)
* `FlagGram.gramSub` — the Gram matrix of the flag in the order `E₁ | (E₂/E₁, E/E₂)`, used for
  `δ²(E; E₁, E/E₁)`; `FlagGram.chartDelta2_sub_eq_of_change` — the term
  `δ²(E; E₁, E/E₁)` of two flags with the same `E₁ ⊂ E` agrees when their frames are related by
  an explicit adapted holomorphic change.
* `RankTwoQuotient.ofChartFrames`, `adjacent_reduction_rankTwo_chartFrames` — the constructor
  and the 10.5 reduction with the frame change in place of `hext`.
* `FlagGram.gramBottom`, `FlagGram.chartDelta2_bottom_eq_sub_of_change` — the sub term of flag
  `m` agrees with the bottom term of flag `m+1` (relabelling `Fin m ⊕ Fin 1 ≃ Fin (m+1)`);
  `ExactSeq.ofChartFrames` — the constructor with frame changes in place of the double
  identification of `ext m`.

## 2. 10.6 near `D`
Work with honest holomorphic frames of `E` throughout. In a reference frame the metric has
Gram matrix `H`; an `L`-adapted frame `F_L` and an `M`-adapted frame `F_M` are invertible
matrices of holomorphic functions (columns in the reference frame, the first block spanning
`L`, resp. `M`), with Gram matrices `F_Lᴴ H F_L`, `F_Mᴴ H F_M`.
* `gram_eq_of_isometry` — if the bundle map `σ` (matrix `S`) is an isometry (`Sᴴ H S = H`) and
  maps `L` to `M`, i.e. `S F_L = F_M P` with `P` adapted, then `F_Lᴴ H F_L = Pᴴ (F_Mᴴ H F_M) P`.
* `bc2Trace_eq_of_isometry` — hence **the `L`-density in `F_L` equals the `M`-density in
  `F_M`** at every point near which such a `σ` exists (the region `U`, including the
  neighbourhood of `D`, where `(ℓ, m)` is not a frame of `E`).
* `chartDelta2_special_frames`, `RankTwoSpecialMetricEq.ofChartFrames`,
  `rankTwo_u_eq_zero_chartFrames` — 10.6 with the cover condition (split on `V`, a swap
  isometry on `U`) phrased in honest frames of `E`; only the algebraic symmetry remains.
-/

@[expose] public noncomputable section

open Finset Matrix Filter
open scoped Topology ComplexOrder

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.DeligneBottChern

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Germ-level frame independence -/

/-- `bc2Trace_frame_change`, with all hypotheses only near `z`. -/
theorem bc2Trace_frame_change_eventually {A : ℂ → Matrix ι ι ℂ} {B : ℂ → Matrix ι κ ℂ}
    {D : ℂ → Matrix κ κ ℂ} {P₁ : ℂ → Matrix ι ι ℂ} {X : ℂ → Matrix ι κ ℂ}
    {P₂ : ℂ → Matrix κ κ ℂ} {z : ℂ} (hA : ∀ᶠ w in 𝓝 z, (A w).PosDef)
    (hP₁ : ∀ᶠ w in 𝓝 z, IsUnit (P₁ w).det)
    (hP₂ : IsUnit (P₂ z).det) (dA : MDiffAt ℝ A z) (dB : MDiffAt ℝ B z)
    (hP₁h : MDiffAt ℂ P₁ z) (hXh : MDiffAt ℂ X z) (hP₂h : MDiffAt ℂ P₂ z) :
    bc2Trace (fun w => (P₁ w)ᴴ * A w * P₁ w) (fun w => (P₁ w)ᴴ * (A w * X w + B w * P₂ w))
        (fun w => (X w)ᴴ * A w * X w + (X w)ᴴ * B w * P₂ w + (P₂ w)ᴴ * (B w)ᴴ * X w +
          (P₂ w)ᴴ * D w * P₂ w) z =
      bc2Trace A B D z := by
  have hAz : (A z).PosDef := hA.self_of_nhds
  have hP₁z : IsUnit (P₁ z).det := hP₁.self_of_nhds
  have hAu : IsUnit (A z).det := isUnit_det_of_posDef' hAz
  have hAH : (A z)ᴴ = A z := hAz.1.eq
  have hP₁H : IsUnit ((P₁ z)ᴴ).det := by rw [det_conjTranspose]; exact hP₁z.star
  have hP₂H : IsUnit ((P₂ z)ᴴ).det := by rw [det_conjTranspose]; exact hP₂.star
  have hR : ∀ᶠ w in 𝓝 z, ((P₁ w)ᴴ * A w * P₁ w)⁻¹ * ((P₁ w)ᴴ * (A w * X w + B w * P₂ w)) =
      (P₁ w)⁻¹ * (X w + (A w)⁻¹ * B w * P₂ w) := (hA.and hP₁).mono fun w hw => by
    have h1 : IsUnit ((P₁ w)ᴴ).det := by rw [det_conjTranspose]; exact hw.2.star
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h1, Matrix.mul_add,
      nonsing_inv_mul_cancel_left _ _ (isUnit_det_of_posDef' hw.1)]
  have dAinv : MDiffAt ℝ (fun w => (A w)⁻¹) z := dA.inv hAu.ne_zero
  have dAB : MDiffAt ℝ (fun w => (A w)⁻¹ * B w) z := dAinv.mul dB
  have hP₁inv : MDiffAt ℂ (fun w => (P₁ w)⁻¹) z := hP₁h.inv hP₁z.ne_zero
  have hα : secondFundamental (fun w => (P₁ w)ᴴ * A w * P₁ w)
      (fun w => (P₁ w)ᴴ * (A w * X w + B w * P₂ w)) z =
      (P₁ z)⁻¹ * secondFundamental A B z * P₂ z := by
    rw [secondFundamental_eq_neg_mdbar, secondFundamental_eq_neg_mdbar,
      mdbar_congr_eventually hR,
      mdbar_mul (MDiffAt.toReal hP₁inv) ((MDiffAt.toReal hXh).add (dAB.mul (MDiffAt.toReal hP₂h))),
      mdbar_holomorphic hP₁inv, mdbar_add (MDiffAt.toReal hXh) (dAB.mul (MDiffAt.toReal hP₂h)),
      mdbar_holomorphic hXh, mdbar_mul dAB (MDiffAt.toReal hP₂h), mdbar_holomorphic hP₂h]
    simp [Matrix.mul_assoc]
  have hS : quotientMetric ((P₁ z)ᴴ * A z * P₁ z) ((P₁ z)ᴴ * (A z * X z + B z * P₂ z))
      ((X z)ᴴ * A z * X z + (X z)ᴴ * B z * P₂ z + (P₂ z)ᴴ * (B z)ᴴ * X z +
        (P₂ z)ᴴ * D z * P₂ z) = (P₂ z)ᴴ * quotientMetric (A z) (B z) (D z) * P₂ z := by
    unfold quotientMetric
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_conjTranspose, hAH,
      Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      mul_nonsing_inv_cancel_left _ _ hP₁z, nonsing_inv_mul_cancel_left _ _ hP₁H,
      mul_nonsing_inv_cancel_left _ _ hAu, nonsing_inv_mul_cancel_left _ _ hAu]
    abel
  rw [bc2Trace, bc2Trace, hα, hS, alphaStarAlpha, alphaStarAlpha, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev]
  set a := secondFundamental A B z
  set S := quotientMetric (A z) (B z) (D z)
  have e : (P₂ z)⁻¹ * (S⁻¹ * ((P₂ z)ᴴ)⁻¹) * ((P₁ z)⁻¹ * a * P₂ z)ᴴ *
      ((P₁ z)ᴴ * A z * P₁ z) * ((P₁ z)⁻¹ * a * P₂ z) =
      (P₂ z)⁻¹ * (S⁻¹ * aᴴ * A z * a * P₂ z) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hP₁z]
    rw [conjTranspose_nonsing_inv, nonsing_inv_mul_cancel_left _ _ hP₁H,
      nonsing_inv_mul_cancel_left _ _ hP₂H]
  rw [e, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hP₂, Matrix.mul_one]

/-- The blocks of `Pᴴ G P` for an adapted change `P = [[P₁, X], [0, P₂]]`. -/
theorem conjTranspose_fromBlocks_mul_fromBlocks (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) (P₁ : Matrix ι ι ℂ) (X : Matrix ι κ ℂ)
    (P₂ : Matrix κ κ ℂ) :
    (fromBlocks P₁ X 0 P₂)ᴴ * fromBlocks A B C D * fromBlocks P₁ X 0 P₂ =
      fromBlocks (P₁ᴴ * A * P₁) (P₁ᴴ * (A * X + B * P₂)) ((Xᴴ * A + P₂ᴴ * C) * P₁)
        (Xᴴ * A * X + Xᴴ * B * P₂ + P₂ᴴ * C * X + P₂ᴴ * D * P₂) := by
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  congr 1
  abel

/-- **Master frame-compatibility statement.** If near `z` the Gram matrix `[[A',B'],[C',D']]` in
one holomorphic adapted frame is `Pᴴ [[A,B],[C,D]] P` (Gram matrix in another one, `C = Bᴴ`)
for a holomorphic adapted change `P = [[P₁, X], [0, P₂]]`, the densities agree at `z`. -/
theorem bc2Trace_eq_of_change {A A' : ℂ → Matrix ι ι ℂ} {B B' : ℂ → Matrix ι κ ℂ}
    {C C' : ℂ → Matrix κ ι ℂ} {D D' : ℂ → Matrix κ κ ℂ} {P₁ : ℂ → Matrix ι ι ℂ}
    {X : ℂ → Matrix ι κ ℂ} {P₂ : ℂ → Matrix κ κ ℂ} {z : ℂ}
    (hrel : ∀ᶠ w in 𝓝 z, fromBlocks (A' w) (B' w) (C' w) (D' w) =
      (fromBlocks (P₁ w) (X w) 0 (P₂ w))ᴴ * fromBlocks (A w) (B w) (C w) (D w) *
        fromBlocks (P₁ w) (X w) 0 (P₂ w))
    (hC : ∀ᶠ w in 𝓝 z, C w = (B w)ᴴ) (hA : ∀ᶠ w in 𝓝 z, (A w).PosDef)
    (hP₁ : ∀ᶠ w in 𝓝 z, IsUnit (P₁ w).det) (hP₂ : IsUnit (P₂ z).det)
    (dA : MDiffAt ℝ A z) (dB : MDiffAt ℝ B z)
    (hP₁h : MDiffAt ℂ P₁ z) (hXh : MDiffAt ℂ X z) (hP₂h : MDiffAt ℂ P₂ z) :
    bc2Trace A' B' D' z = bc2Trace A B D z := by
  have h := (hrel.and hC).mono fun w hw => by
    rw [conjTranspose_fromBlocks_mul_fromBlocks, hw.2] at hw
    exact Matrix.fromBlocks_inj.mp hw.1
  rw [← bc2Trace_frame_change_eventually (D := D) hA hP₁ hP₂ dA dB hP₁h hXh hP₂h]
  exact bc2Trace_congr_eventually (h.mono fun w hw => hw.1) (h.mono fun w hw => hw.2.1)
    (h.mono fun w hw => hw.2.2.2)

/-- Invariance of `Tr(α*α)` under relabelling the quotient frame. -/
theorem bc2Trace_reindex {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (e : κ' ≃ κ)
    (A : ℂ → Matrix ι ι ℂ) (B : ℂ → Matrix ι κ ℂ) (D : ℂ → Matrix κ κ ℂ) (z : ℂ) :
    bc2Trace A (fun w => (B w).submatrix id e) (fun w => (D w).submatrix e e) z =
      bc2Trace A B D z := by
  have hsf : secondFundamental A (fun w => (B w).submatrix id e) z =
      (secondFundamental A B z).submatrix id e := by
    ext i k; simp [secondFundamental, mul_apply]
  have hq : quotientMetric (A z) ((B z).submatrix id e) ((D z).submatrix e e) =
      (quotientMetric (A z) (B z) (D z)).submatrix e e := by
    ext k l; simp [quotientMetric, mul_apply, conjTranspose_apply]
  have hbij : Function.Bijective (id : ι → ι) := Function.bijective_id
  rw [bc2Trace, bc2Trace, hsf, hq, alphaStarAlpha, alphaStarAlpha,
    show (quotientMetric (A z) (B z) (D z)).submatrix e e =
      (quotientMetric (A z) (B z) (D z)).submatrix ⇑e ⇑e from rfl, inv_submatrix_equiv,
    conjTranspose_submatrix]
  set S := (quotientMetric (A z) (B z) (D z))⁻¹
  set a := secondFundamental A B z
  have : S.submatrix e e * aᴴ.submatrix e id * A z * a.submatrix id e =
      (S * aᴴ * A z * a).submatrix e e := by
    rw [submatrix_mul (S * aᴴ * A z) a e (id : ι → ι) e hbij,
      submatrix_mul (S * aᴴ) (A z) e (id : ι → ι) id hbij,
      submatrix_mul S aᴴ e e id e.bijective, submatrix_id_id]
  rw [this]
  simp only [trace, diag_apply, submatrix_apply]
  exact e.sum_comp (fun k => (S * aᴴ * A z * a) k k)


/-! ### Frame compatibility for flags -/

section FlagFrames

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

namespace FlagGram

/-- The Gram matrix of the flag in the order `E₁ | (E₂/E₁-lift, E/E₂-lift)`: the data of
`δ²(E; E₁, E/E₁)`. -/
def gramSub (G : FlagGram ι₁ ι₂ ι₃) (w : ℂ) :
    Matrix (ι₁ ⊕ (ι₂ ⊕ ι₃)) (ι₁ ⊕ (ι₂ ⊕ ι₃)) ℂ :=
  fromBlocks (G.a w) (G.Brow w) (G.Brow w)ᴴ (G.D₂₃ w)

theorem smooth_Brow {G : FlagGram ι₁ ι₂ ι₃} (hs : G.Smooth) (z : ℂ) : MDiffAt ℝ G.Brow z :=
  MDiffAt.fromCols (hs z).2.1 (hs z).2.2.1

/-- **Frame compatibility of `δ²(E; E₁, E/E₁)`.** Two flags with the same `E₁ ⊂ E` whose frames
(in the order `E₁ | Q`) are related by a holomorphic adapted change `[[P₁, X], [0, P₂]]` have the
same chart form `δ²(E; E₁, E/E₁)`. -/
theorem chartDelta2_sub_eq_of_change (GF GG : FlagGram ι₁ ι₂ ι₃)
    (hGF : ∀ w, (GF.gram w).PosDef) (sF : GF.Smooth) (P₁ : ℂ → Matrix ι₁ ι₁ ℂ)
    (X : ℂ → Matrix ι₁ (ι₂ ⊕ ι₃) ℂ) (P₂ : ℂ → Matrix (ι₂ ⊕ ι₃) (ι₂ ⊕ ι₃) ℂ)
    (hrel : ∀ w, GG.gramSub w =
      (fromBlocks (P₁ w) (X w) 0 (P₂ w))ᴴ * GF.gramSub w * fromBlocks (P₁ w) (X w) 0 (P₂ w))
    (hP₁ : ∀ w, IsUnit (P₁ w).det) (hP₂ : ∀ w, IsUnit (P₂ w).det)
    (hP₁h : ∀ z, MDiffAt ℂ P₁ z) (hXh : ∀ z, MDiffAt ℂ X z) (hP₂h : ∀ z, MDiffAt ℂ P₂ z) :
    ArithCoh.Jorgenson.DeligneIC2.chartDelta2 GG.a GG.Brow GG.D₂₃ =
      ArithCoh.Jorgenson.DeligneIC2.chartDelta2 GF.a GF.Brow GF.D₂₃ := by
  funext z
  simp only [ArithCoh.Jorgenson.DeligneIC2.chartDelta2]
  congr 1
  exact bc2Trace_eq_of_change (C := fun w => (GF.Brow w)ᴴ) (C' := fun w => (GG.Brow w)ᴴ)
    (Eventually.of_forall hrel) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun w => posDef_induced (posDef_induced (hGF w)))
    (Eventually.of_forall hP₁) (hP₂ z) (sF z).1 (smooth_Brow sF z) (hP₁h z) (hXh z) (hP₂h z)

/-- **The sub term of one flag is the bottom term of the next.** For flags
`E₁ ⊂ E₂ ⊂ E` (`G`) and `E₁ ⊂ E ⊂ E⁺` (`G'`, with `E/E₁` framed by `κ' ≃ ι₂ ⊕ ι₃`), if the
frames of `E` are related by a holomorphic adapted change, then
`δ²(E; E₁, E/E₁)` computed from `G` (sub) and from `G'` (bottom) agree. -/
theorem chartDelta2_bottom_eq_sub_of_change {κ' ι₄ : Type*} [Fintype κ'] [DecidableEq κ']
    [Fintype ι₄] [DecidableEq ι₄] (G : FlagGram ι₁ ι₂ ι₃) (G' : FlagGram ι₁ κ' ι₄)
    (f : (ι₂ ⊕ ι₃) ≃ κ') (hG : ∀ w, (G.gram w).PosDef) (sG : G.Smooth)
    (P₁ : ℂ → Matrix ι₁ ι₁ ℂ) (X : ℂ → Matrix ι₁ (ι₂ ⊕ ι₃) ℂ)
    (P₂ : ℂ → Matrix (ι₂ ⊕ ι₃) (ι₂ ⊕ ι₃) ℂ)
    (hrel : ∀ w, fromBlocks (G'.a w) ((G'.b w).submatrix id f) ((G'.b w).submatrix id f)ᴴ
        ((G'.d w).submatrix f f) =
      (fromBlocks (P₁ w) (X w) 0 (P₂ w))ᴴ * G.gramSub w * fromBlocks (P₁ w) (X w) 0 (P₂ w))
    (hP₁ : ∀ w, IsUnit (P₁ w).det) (hP₂ : ∀ w, IsUnit (P₂ w).det)
    (hP₁h : ∀ z, MDiffAt ℂ P₁ z) (hXh : ∀ z, MDiffAt ℂ X z) (hP₂h : ∀ z, MDiffAt ℂ P₂ z) :
    ArithCoh.Jorgenson.DeligneIC2.chartDelta2 G'.a G'.b G'.d =
      ArithCoh.Jorgenson.DeligneIC2.chartDelta2 G.a G.Brow G.D₂₃ := by
  funext z
  simp only [ArithCoh.Jorgenson.DeligneIC2.chartDelta2]
  congr 1
  rw [← bc2Trace_reindex f G'.a G'.b G'.d z]
  exact bc2Trace_eq_of_change (C := fun w => (G.Brow w)ᴴ)
    (C' := fun w => ((G'.b w).submatrix id f)ᴴ)
    (Eventually.of_forall hrel) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun w => posDef_induced (posDef_induced (hG w)))
    (Eventually.of_forall hP₁) (hP₂ z) (sG z).1 (smooth_Brow sG z) (hP₁h z) (hXh z) (hP₂h z)

end FlagGram

end FlagFrames

/-! ### 10.6 near `D`: swap isometries in honest frames -/

section Isometry

/-- The Gram matrix of the metric `H` (in a reference frame) in the frame `F`. -/
def gramIn (H F : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (w : ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  (F w)ᴴ * H w * F w

/-- Gram blocks of an adapted frame `F`: sub/sub. -/
def blk₁₁ (H F : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (w : ℂ) : Matrix ι ι ℂ := (gramIn H F w).toBlocks₁₁
/-- Gram blocks of an adapted frame `F`: sub/quotient-lift. -/
def blk₁₂ (H F : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (w : ℂ) : Matrix ι κ ℂ := (gramIn H F w).toBlocks₁₂
/-- Gram blocks of an adapted frame `F`: quotient-lift/sub. -/
def blk₂₁ (H F : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (w : ℂ) : Matrix κ ι ℂ := (gramIn H F w).toBlocks₂₁
/-- Gram blocks of an adapted frame `F`: quotient-lift/quotient-lift. -/
def blk₂₂ (H F : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (w : ℂ) : Matrix κ κ ℂ := (gramIn H F w).toBlocks₂₂

/-- An isometry `σ` (`Sᴴ H S = H`) mapping the `L`-adapted frame `F_L` to an `M`-adapted frame
(`S F_L = F_M P`) identifies the Gram matrices: `F_Lᴴ H F_L = Pᴴ (F_Mᴴ H F_M) P`. -/
theorem gram_eq_of_isometry {n : Type*} [Fintype n] {H S FL FM P : Matrix n n ℂ}
    (hS : Sᴴ * H * S = H) (hrel : S * FL = FM * P) :
    FLᴴ * H * FL = Pᴴ * (FMᴴ * H * FM) * P := by
  calc FLᴴ * H * FL = FLᴴ * (Sᴴ * H * S) * FL := by rw [hS]
    _ = (S * FL)ᴴ * H * (S * FL) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hrel]; simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem toBlocks₂₁_eq_of_isHermitian {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (hM : M.IsHermitian) :
    M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
  ext i j
  simp only [toBlocks₂₁, toBlocks₁₂, conjTranspose_apply, of_apply]
  exact (hM.apply (Sum.inr i) (Sum.inl j)).symm

theorem toBlocks₁₁_posDef {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (hM : M.PosDef) :
    M.toBlocks₁₁.PosDef := by
  have e : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ = M := by
    rw [← toBlocks₂₁_eq_of_isHermitian hM.1, fromBlocks_toBlocks]
  exact posDef_induced (e ▸ hM)

theorem gramIn_posDef {H F : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} {w : ℂ} (hH : (H w).PosDef)
    (hF : IsUnit (F w).det) : (gramIn H F w).PosDef :=
  hH.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hF))

theorem MDiffAt.gramIn {H F : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} {z : ℂ} (dH : MDiffAt ℝ H z)
    (dF : MDiffAt ℝ F z) : MDiffAt ℝ (gramIn H F) z :=
  (dF.conjTranspose.mul dH).mul dF

/-- The data of a swap isometry near `z`: a bundle map `σ` (matrix `S` in the reference frame),
isometric near `z`, mapping the `L`-adapted frame `F_L` into an `M`-adapted frame:
`S F_L = F_M [[P₁, X], [0, P₂]]` with a holomorphic adapted change. -/
structure SwapIsometryGerm (H FL FM : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (z : ℂ) where
  S : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ
  P₁ : ℂ → Matrix ι ι ℂ
  X : ℂ → Matrix ι κ ℂ
  P₂ : ℂ → Matrix κ κ ℂ
  isometry : ∀ᶠ w in 𝓝 z, (S w)ᴴ * H w * S w = H w
  maps : ∀ᶠ w in 𝓝 z, S w * FL w = FM w * fromBlocks (P₁ w) (X w) 0 (P₂ w)
  unit₁ : ∀ᶠ w in 𝓝 z, IsUnit (P₁ w).det
  unit₂ : IsUnit (P₂ z).det
  holo₁ : MDiffAt ℂ P₁ z
  holoX : MDiffAt ℂ X z
  holo₂ : MDiffAt ℂ P₂ z

/-- **10.6 on `U` (including near `D`), in honest frames.** If near `z` the metric `H` is
positive definite, the `M`-adapted frame `F_M` is invertible and smooth, and a swap isometry
maps `L` to `M`, then the `L`-density in `F_L` equals the `M`-density in `F_M` at `z`. -/
theorem bc2Trace_eq_of_isometry {H FL FM : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} {z : ℂ}
    (hH : ∀ᶠ w in 𝓝 z, (H w).PosDef) (hFM : ∀ᶠ w in 𝓝 z, IsUnit (FM w).det)
    (dH : MDiffAt ℝ H z) (dFM : MDiffAt ℝ FM z) (σ : SwapIsometryGerm H FL FM z) :
    bc2Trace (blk₁₁ H FL) (blk₁₂ H FL) (blk₂₂ H FL) z =
      bc2Trace (blk₁₁ H FM) (blk₁₂ H FM) (blk₂₂ H FM) z := by
  have dG := MDiffAt.gramIn dH dFM
  refine bc2Trace_eq_of_change (C := blk₂₁ H FM) (C' := blk₂₁ H FL) (P₁ := σ.P₁) (X := σ.X)
    (P₂ := σ.P₂) ?_ ?_ ?_ σ.unit₁ σ.unit₂ (fun i k => dG (Sum.inl i) (Sum.inl k))
    (fun i k => dG (Sum.inl i) (Sum.inr k)) σ.holo₁ σ.holoX σ.holo₂
  · refine (σ.isometry.and σ.maps).mono fun w hw => ?_
    simp only [blk₁₁, blk₁₂, blk₂₁, blk₂₂, fromBlocks_toBlocks, gramIn]
    exact gram_eq_of_isometry hw.1 hw.2
  · exact (hH.and hFM).mono fun w hw =>
      toBlocks₂₁_eq_of_isHermitian (gramIn_posDef hw.1 hw.2).1
  · exact (hH.and hFM).mono fun w hw => toBlocks₁₁_posDef (gramIn_posDef hw.1 hw.2)

/-- **Region `V`, in honest frames**: if `F`'s cross block vanishes near `z` (the metric splits
along `F`), the density vanishes at `z`. -/
theorem bc2Trace_blk_split {H F : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} {z : ℂ}
    (h : ∀ᶠ w in 𝓝 z, blk₁₂ H F w = 0) : bc2Trace (blk₁₁ H F) (blk₁₂ H F) (blk₂₂ H F) z = 0 :=
  bc2Trace_split_local h

end Isometry

end ArithCoh.Jorgenson.DeligneBottChern

namespace ArithCoh.Jorgenson.DeligneIC2

open ArithCoh.Jorgenson.DeligneBottChern

/-! ### 1. Constructors with frame changes in place of `hext` -/

section Constructors

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]
  {Fun Ω11S Ω22 : Type*} [AddCommGroup Fun] [AddCommGroup Ω11S] [AddCommGroup Ω22]
  {T : FamilyForms Fun Ω11S (ℂ → ℂ) Ω22}

/-- `RankTwoQuotient.ofChart` with the common term `δ²(E_{≤k+2}; E_{≤k}, Q)` matched by an
explicit holomorphic adapted change between the two flags' frames (instead of `hext`). -/
def RankTwoQuotient.ofChartFrames {r : ℕ} {F G : FiltrationData T r} {k : ℕ}
    (QF QG : FiltrationData T 2) (GF GG : FlagGram ι₁ ι₂ ι₃)
    (hGF : ∀ w, (GF.gram w).PosDef) (hGG : ∀ w, (GG.gram w).PosDef)
    (sF : GF.Smooth) (sG : GG.Smooth)
    (pairF : QF.pairLog 0 1 = F.pairLog k (k + 1)) (pairG : QG.pairLog 0 1 = G.pairLog k (k + 1))
    (dFk : F.delta2 k = chartDelta2 GF.a GF.b GF.d)
    (dFk1 : F.delta2 (k + 1) = chartDelta2 GF.A₁₂ GF.B₃ GF.f)
    (dGk : G.delta2 k = chartDelta2 GG.a GG.b GG.d)
    (dGk1 : G.delta2 (k + 1) = chartDelta2 GG.A₁₂ GG.B₃ GG.f)
    (dQF0 : QF.delta2 0 = 0) (dQF1 : QF.delta2 1 = chartDelta2 GF.s₂₂ GF.s₂₃ GF.s₃₃)
    (dQG0 : QG.delta2 0 = 0) (dQG1 : QG.delta2 1 = chartDelta2 GG.s₂₂ GG.s₂₃ GG.s₃₃)
    (P₁ : ℂ → Matrix ι₁ ι₁ ℂ) (X : ℂ → Matrix ι₁ (ι₂ ⊕ ι₃) ℂ)
    (P₂ : ℂ → Matrix (ι₂ ⊕ ι₃) (ι₂ ⊕ ι₃) ℂ)
    (hrel : ∀ w, GG.gramSub w =
      (fromBlocks (P₁ w) (X w) 0 (P₂ w))ᴴ * GF.gramSub w * fromBlocks (P₁ w) (X w) 0 (P₂ w))
    (hP₁ : ∀ w, IsUnit (P₁ w).det) (hP₂ : ∀ w, IsUnit (P₂ w).det)
    (hP₁h : ∀ z, MDiffAt ℂ P₁ z) (hXh : ∀ z, MDiffAt ℂ X z) (hP₂h : ∀ z, MDiffAt ℂ P₂ z) :
    RankTwoQuotient F G k :=
  RankTwoQuotient.ofChart QF QG GF GG hGF hGG sF sG pairF pairG dFk dFk1 dGk dGk1 dQF0 dQF1
    dQG0 dQG1
    (FlagGram.chartDelta2_sub_eq_of_change GF GG hGF sF P₁ X P₂ hrel hP₁ hP₂ hP₁h hXh hP₂h).symm

/-- **10.5, reduction to rank two**, with frame changes in place of `hext`. -/
theorem adjacent_reduction_rankTwo_chartFrames {r : ℕ} {F G : FiltrationData T r} {k : ℕ}
    (h : Adjacent F G k) (QF QG : FiltrationData T 2) (GF GG : FlagGram ι₁ ι₂ ι₃)
    (hGF : ∀ w, (GF.gram w).PosDef) (hGG : ∀ w, (GG.gram w).PosDef)
    (sF : GF.Smooth) (sG : GG.Smooth)
    (pairF : QF.pairLog 0 1 = F.pairLog k (k + 1)) (pairG : QG.pairLog 0 1 = G.pairLog k (k + 1))
    (dFk : F.delta2 k = chartDelta2 GF.a GF.b GF.d)
    (dFk1 : F.delta2 (k + 1) = chartDelta2 GF.A₁₂ GF.B₃ GF.f)
    (dGk : G.delta2 k = chartDelta2 GG.a GG.b GG.d)
    (dGk1 : G.delta2 (k + 1) = chartDelta2 GG.A₁₂ GG.B₃ GG.f)
    (dQF0 : QF.delta2 0 = 0) (dQF1 : QF.delta2 1 = chartDelta2 GF.s₂₂ GF.s₂₃ GF.s₃₃)
    (dQG0 : QG.delta2 0 = 0) (dQG1 : QG.delta2 1 = chartDelta2 GG.s₂₂ GG.s₂₃ GG.s₃₃)
    (P₁ : ℂ → Matrix ι₁ ι₁ ℂ) (X : ℂ → Matrix ι₁ (ι₂ ⊕ ι₃) ℂ)
    (P₂ : ℂ → Matrix (ι₂ ⊕ ι₃) (ι₂ ⊕ ι₃) ℂ)
    (hrel : ∀ w, GG.gramSub w =
      (fromBlocks (P₁ w) (X w) 0 (P₂ w))ᴴ * GF.gramSub w * fromBlocks (P₁ w) (X w) 0 (P₂ w))
    (hP₁ : ∀ w, IsUnit (P₁ w).det) (hP₂ : ∀ w, IsUnit (P₂ w).det)
    (hP₁h : ∀ z, MDiffAt ℂ P₁ z) (hXh : ∀ z, MDiffAt ℂ X z) (hP₂h : ∀ z, MDiffAt ℂ P₂ z) :
    F.ic2LogNorm r - G.ic2LogNorm r = QF.ic2LogNorm 2 - QG.ic2LogNorm 2 :=
  adjacent_reduction_rankTwo h (RankTwoQuotient.ofChartFrames QF QG GF GG hGF hGG sF sG pairF
    pairG dFk dFk1 dGk dGk1 dQF0 dQF1 dQG0 dQG1 P₁ X P₂ hrel hP₁ hP₂ hP₁h hXh hP₂h)

/-- `ExactSeq.ofChart` with `ext m := δ²(E_{≤r₁+m}; E', ·)` read off flag `m` (bottom term),
and its agreement with the sub term of flag `m − 1` supplied by an explicit holomorphic adapted
change of frames of `E_{≤r₁+m}` (relabelling `Fin m ⊕ Fin 1 ≃ Fin (m+1)`). -/
def ExactSeq.ofChartFrames {r₁ r₂ : ℕ} {E' : FiltrationData T r₁} {E'' : FiltrationData T r₂}
    {E : FiltrationData T (r₁ + r₂)} (G : (m : ℕ) → FlagGram (Fin r₁) (Fin m) (Fin 1))
    (hG : ∀ m < r₂, ∀ w, ((G m).gram w).PosDef) (hs : ∀ m < r₂, (G m).Smooth)
    (P₁ : ℕ → ℂ → Matrix (Fin r₁) (Fin r₁) ℂ) (X : (m : ℕ) → ℂ → Matrix (Fin r₁) (Fin m ⊕ Fin 1) ℂ)
    (P₂ : (m : ℕ) → ℂ → Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℂ)
    (hrel : ∀ m < r₂, ∀ w,
      fromBlocks ((G (m + 1)).a w) (((G (m + 1)).b w).submatrix id finSumFinEquiv)
          (((G (m + 1)).b w).submatrix id finSumFinEquiv)ᴴ
          (((G (m + 1)).d w).submatrix finSumFinEquiv finSumFinEquiv) =
        (fromBlocks (P₁ m w) (X m w) 0 (P₂ m w))ᴴ * (G m).gramSub w *
          fromBlocks (P₁ m w) (X m w) 0 (P₂ m w))
    (hP₁ : ∀ m < r₂, ∀ w, IsUnit (P₁ m w).det) (hP₂ : ∀ m < r₂, ∀ w, IsUnit (P₂ m w).det)
    (hP₁h : ∀ m < r₂, ∀ z, MDiffAt ℂ (P₁ m) z) (hXh : ∀ m < r₂, ∀ z, MDiffAt ℂ (X m) z)
    (hP₂h : ∀ m < r₂, ∀ z, MDiffAt ℂ (P₂ m) z)
    (hsub : ∀ l < r₁, E.delta2 l = E'.delta2 l)
    (hE : ∀ m < r₂, E.delta2 (r₁ + m) = chartDelta2 (G m).A₁₂ (G m).B₃ (G m).f)
    (hE'' : ∀ m < r₂, E''.delta2 m = chartDelta2 (G m).s₂₂ (G m).s₂₃ (G m).s₃₃)
    (pair_sub : ∀ j < r₁, ∀ i < j, E.pairLog i j = E'.pairLog i j)
    (pair_quot : ∀ j < r₂, ∀ i < j, E.pairLog (r₁ + i) (r₁ + j) = E''.pairLog i j) :
    ExactSeq E' E'' E :=
  ExactSeq.ofChart (fun m => chartDelta2 (G m).a (G m).b (G m).d) G hG hs hsub hE rfl
    (fun _ _ => rfl)
    (fun m hm => FlagGram.chartDelta2_bottom_eq_sub_of_change (G m) (G (m + 1)) finSumFinEquiv
      (hG m hm) (hs m hm) (P₁ m) (X m) (P₂ m) (hrel m hm) (hP₁ m hm) (hP₂ m hm) (hP₁h m hm)
      (hXh m hm) (hP₂h m hm))
    hE'' pair_sub pair_quot

end Constructors

/-! ### 2. 10.6 in honest frames of `E` -/

section SpecialFrames

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Fun Ω11S Ω22 : Type*} [AddCommGroup Fun] [AddCommGroup Ω11S] [AddCommGroup Ω22]
  {T : FamilyForms Fun Ω11S (ℂ → ℂ) Ω22}

/-- The cover condition of 10.6 at `z`, in honest frames: either the metric splits along both
adapted frames near `z` (region `V`), or a swap isometry maps `L` to `M` near `z` (region `U`,
including the neighbourhood of `D`). -/
def SpecialAt (H FL FM : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (z : ℂ) : Prop :=
  ((∀ᶠ w in 𝓝 z, blk₁₂ H FL w = 0) ∧ ∀ᶠ w in 𝓝 z, blk₁₂ H FM w = 0) ∨
    Nonempty (SwapIsometryGerm H FL FM z)

/-- **10.6, the Bott–Chern forms, in honest frames.** -/
theorem chartDelta2_special_frames {H FL FM : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (hH : ∀ w, (H w).PosDef) (hFM : ∀ w, IsUnit (FM w).det) (dH : ∀ z, MDiffAt ℝ H z)
    (dFM : ∀ z, MDiffAt ℝ FM z) (hcover : ∀ z, SpecialAt H FL FM z) :
    chartDelta2 (blk₁₁ H FL) (blk₁₂ H FL) (blk₂₂ H FL) =
      chartDelta2 (blk₁₁ H FM) (blk₁₂ H FM) (blk₂₂ H FM) := by
  funext z
  have h : bc2Trace (blk₁₁ H FL) (blk₁₂ H FL) (blk₂₂ H FL) z =
      bc2Trace (blk₁₁ H FM) (blk₁₂ H FM) (blk₂₂ H FM) z := by
    rcases hcover z with ⟨hL, hM⟩ | hσ
    · rw [bc2Trace_blk_split hL, bc2Trace_blk_split hM]
    · obtain ⟨σ⟩ := hσ
      exact bc2Trace_eq_of_isometry (Eventually.of_forall hH) (Eventually.of_forall hFM) (dH z)
        (dFM z) σ
  simp only [chartDelta2, h]

/-- **Inhabitant of `RankTwoSpecialMetricEq` in honest frames of `E`** (`F_L` adapted to `L`,
`F_M` adapted to `M`, both frames of `E` on the whole chart, including near `D`). Only the
algebraic symmetry `hswap` of Lemma 10.6 remains a hypothesis. -/
def RankTwoSpecialMetricEq.ofChartFrames (QF QG : FiltrationData T 2)
    {H FL FM : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (hH : ∀ w, (H w).PosDef) (hFM : ∀ w, IsUnit (FM w).det) (dH : ∀ z, MDiffAt ℝ H z)
    (dFM : ∀ z, MDiffAt ℝ FM z) (hcover : ∀ z, SpecialAt H FL FM z)
    (dF0 : QF.delta2 0 = 0) (dF1 : QF.delta2 1 = chartDelta2 (blk₁₁ H FL) (blk₁₂ H FL) (blk₂₂ H FL))
    (dG0 : QG.delta2 0 = 0) (dG1 : QG.delta2 1 = chartDelta2 (blk₁₁ H FM) (blk₁₂ H FM) (blk₂₂ H FM))
    {X : Type*} (ofReal : ℝ →+ Fun) (intF intG : Fun) (ptsF ptsG : Finset X) (nF nG : X → ℤ)
    (νF νG : X → ℝ)
    (hpairF : QF.pairLog 0 1 = intF + ofReal (∑ x ∈ ptsF, (nF x : ℝ) * Real.log (νF x)))
    (hpairG : QG.pairLog 0 1 = intG + ofReal (∑ x ∈ ptsG, (nG x : ℝ) * Real.log (νG x)))
    (hνF : ∀ x ∈ ptsF, νF x = 1) (hνG : ∀ x ∈ ptsG, νG x = 1)
    (hswap : intF = intG) : RankTwoSpecialMetricEq QF QG where
  intF := intF
  intG := intG
  ptF := ofReal (∑ x ∈ ptsF, (nF x : ℝ) * Real.log (νF x))
  ptG := ofReal (∑ x ∈ ptsG, (nG x : ℝ) * Real.log (νG x))
  pair_split_F := hpairF
  pair_split_G := hpairG
  point_terms_vanish_F := by rw [pointTerm_eq_zero ptsF nF νF hνF, map_zero]
  point_terms_vanish_G := by rw [pointTerm_eq_zero ptsG nG νG hνG, map_zero]
  bottChern_eq := by
    rw [dF0, dF1, dG0, dG1, chartDelta2_special_frames hH hFM dH dFM hcover]
  swap_symmetric := hswap

/-- **10.6 in honest frames**: `u(F,G) = 0` for the special metric, given only the algebraic
symmetry of Lemma 10.6. -/
theorem rankTwo_u_eq_zero_chartFrames (QF QG : FiltrationData T 2)
    {H FL FM : ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ}
    (hH : ∀ w, (H w).PosDef) (hFM : ∀ w, IsUnit (FM w).det) (dH : ∀ z, MDiffAt ℝ H z)
    (dFM : ∀ z, MDiffAt ℝ FM z) (hcover : ∀ z, SpecialAt H FL FM z)
    (dF0 : QF.delta2 0 = 0) (dF1 : QF.delta2 1 = chartDelta2 (blk₁₁ H FL) (blk₁₂ H FL) (blk₂₂ H FL))
    (dG0 : QG.delta2 0 = 0) (dG1 : QG.delta2 1 = chartDelta2 (blk₁₁ H FM) (blk₁₂ H FM) (blk₂₂ H FM))
    {X : Type*} (ofReal : ℝ →+ Fun) (intF intG : Fun) (ptsF ptsG : Finset X) (nF nG : X → ℤ)
    (νF νG : X → ℝ)
    (hpairF : QF.pairLog 0 1 = intF + ofReal (∑ x ∈ ptsF, (nF x : ℝ) * Real.log (νF x)))
    (hpairG : QG.pairLog 0 1 = intG + ofReal (∑ x ∈ ptsG, (nG x : ℝ) * Real.log (νG x)))
    (hνF : ∀ x ∈ ptsF, νF x = 1) (hνG : ∀ x ∈ ptsG, νG x = 1)
    (hswap : intF = intG) : QF.ic2LogNorm 2 - QG.ic2LogNorm 2 = 0 :=
  rankTwo_u_eq_zero_of_eq (RankTwoSpecialMetricEq.ofChartFrames QF QG hH hFM dH dFM hcover
    dF0 dF1 dG0 dG1 ofReal intF intG ptsF ptsG nF nG νF νG hpairF hpairG hνF hνG hswap)

end SpecialFrames

end ArithCoh.Jorgenson.DeligneIC2
