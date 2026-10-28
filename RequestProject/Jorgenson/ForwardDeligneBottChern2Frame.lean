module

public import RequestProject.Jorgenson.ForwardDeligneBottChern2Flag

/-!
# Chart Bott–Chern forms in degree two: frame independence, integrated transitivity, 10.6

Continuation of `ForwardDeligneBottChern2Flag` (same chart model).

## Proved
* `bc2Trace_frame_change` — **the chart density `Tr(α*α)` does not depend on the holomorphic
  adapted frame**: under `e' = e·[[P₁, X], [0, P₂]]` (`P₁, X, P₂` holomorphic, `P₁, P₂`
  invertible) the Gram blocks become `P₁ᴴAP₁`, `P₁ᴴ(AX + BP₂)`, … and
  `a' = P₁⁻¹ a P₂`, `S' = P₂ᴴ S P₂`, so `Tr(S'⁻¹ a'ᴴ A' a') = Tr(S⁻¹ aᴴ A a)`.
  (So `δ²(h; h', h'')` is a well-defined form, and is natural under holomorphic isometries.)
* `delta2Coeff_flag`, `bc2Integrand_flag`, `bottChernExponent_flag` — the flag identity of
  `bc2Trace_flag` for the forms `δ² = (1/2πi)Tr(α*α)` (any curvature `K''` in the
  transgression), for the real densities, and for the chart integrals `∫ δ²`.
* **10.6 on the chart (the Bott–Chern part of the special metric).** For rank two, the
  filtration by `L` in the frame `(ℓ, m)` has blocks `(A, B, D)`, the filtration by `M` in the
  frame `(m, ℓ)` has blocks `(D, Bᴴ, A)`.
  - `bc2Trace_split_local` — where the metric splits (`B ≡ 0` near `z`, region `V`) the density
    vanishes (the germ version of `bottChernExponent_split`);
  - `bc2Trace_swap_local` — where the metric is invariant under `ℓ ↔ m` (`A = D`, `B = Bᴴ`
    near `z`, region `U`) the two densities agree;
  - `bc2Integrand_special`, `bottChernExponent_special` — for a metric that near each point is
    split or swap-invariant (the cover `X = U ∪ V`), the two Bott–Chern integrals coincide:
    `∫ δ²_L = ∫ δ²_M`. (They need not vanish on `U`; only their equality enters `u(F,G)`.)
-/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped ComplexOrder Topology
open ArithCoh.Archimedean

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.DeligneBottChern

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Germs -/

theorem localDbar_congr_eventually {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    localDbar f z = localDbar g z := by
  unfold localDbar; rw [h.fderiv_eq]

theorem mdbar_congr_eventually {m n : Type*} {P Q : ℂ → Matrix m n ℂ} {z : ℂ}
    (h : ∀ᶠ w in 𝓝 z, P w = Q w) : mdbar P z = mdbar Q z := by
  ext i k
  exact localDbar_congr_eventually (h.mono fun w hw => by simp only [hw])

/-- `Tr(α*α)` at `z` only depends on the germ of the Gram blocks at `z`. -/
theorem bc2Trace_congr_eventually {A A' : ℂ → Matrix ι ι ℂ} {B B' : ℂ → Matrix ι κ ℂ}
    {D D' : ℂ → Matrix κ κ ℂ} {z : ℂ} (hA : ∀ᶠ w in 𝓝 z, A w = A' w)
    (hB : ∀ᶠ w in 𝓝 z, B w = B' w) (hD : ∀ᶠ w in 𝓝 z, D w = D' w) :
    bc2Trace A B D z = bc2Trace A' B' D' z := by
  have hsf : secondFundamental A B z = secondFundamental A' B' z := by
    rw [secondFundamental_eq_neg_mdbar, secondFundamental_eq_neg_mdbar,
      mdbar_congr_eventually ((hA.and hB).mono fun w hw => by rw [hw.1, hw.2])]
  rw [bc2Trace, bc2Trace, hsf, hA.self_of_nhds, hB.self_of_nhds, hD.self_of_nhds]

/-! ### Frame independence -/

theorem MDiffAt.toReal {m n : Type*} {Q : ℂ → Matrix m n ℂ} {z : ℂ} (h : MDiffAt ℂ Q z) :
    MDiffAt ℝ Q z := fun i k => (h i k).restrictScalars ℝ

/-- **Frame independence of `Tr(α*α)`.** For a holomorphic change of adapted frame
`[[P₁, X], [0, P₂]]` the Gram blocks become `A' = P₁ᴴAP₁`, `B' = P₁ᴴ(AX + BP₂)`,
`D' = XᴴAX + XᴴBP₂ + P₂ᴴBᴴX + P₂ᴴDP₂`, and the density is unchanged. -/
theorem bc2Trace_frame_change {A : ℂ → Matrix ι ι ℂ} {B : ℂ → Matrix ι κ ℂ}
    {D : ℂ → Matrix κ κ ℂ} {P₁ : ℂ → Matrix ι ι ℂ} {X : ℂ → Matrix ι κ ℂ}
    {P₂ : ℂ → Matrix κ κ ℂ} {z : ℂ} (hA : ∀ w, (A w).PosDef) (hP₁ : ∀ w, IsUnit (P₁ w).det)
    (hP₂ : IsUnit (P₂ z).det) (dA : MDiffAt ℝ A z) (dB : MDiffAt ℝ B z)
    (hP₁h : MDiffAt ℂ P₁ z) (hXh : MDiffAt ℂ X z) (hP₂h : MDiffAt ℂ P₂ z) :
    bc2Trace (fun w => (P₁ w)ᴴ * A w * P₁ w) (fun w => (P₁ w)ᴴ * (A w * X w + B w * P₂ w))
        (fun w => (X w)ᴴ * A w * X w + (X w)ᴴ * B w * P₂ w + (P₂ w)ᴴ * (B w)ᴴ * X w +
          (P₂ w)ᴴ * D w * P₂ w) z =
      bc2Trace A B D z := by
  have hAu : ∀ w, IsUnit (A w).det := fun w => isUnit_det_of_posDef' (hA w)
  have hAH : ∀ w, (A w)ᴴ = A w := fun w => (hA w).1.eq
  have hAinv : ∀ w, ((A w)⁻¹)ᴴ = (A w)⁻¹ := fun w => (hA w).1.inv.eq
  have hP₁H : ∀ w, IsUnit ((P₁ w)ᴴ).det := fun w => by
    rw [det_conjTranspose]; exact (hP₁ w).star
  have hP₂H : IsUnit ((P₂ z)ᴴ).det := by rw [det_conjTranspose]; exact hP₂.star
  -- `A'⁻¹ B' = P₁⁻¹ (X + A⁻¹ B P₂)` everywhere
  have hR : ∀ w, ((P₁ w)ᴴ * A w * P₁ w)⁻¹ * ((P₁ w)ᴴ * (A w * X w + B w * P₂ w)) =
      (P₁ w)⁻¹ * (X w + (A w)⁻¹ * B w * P₂ w) := fun w => by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (hP₁H w), Matrix.mul_add,
      nonsing_inv_mul_cancel_left _ _ (hAu w)]
  -- the new second fundamental form
  have dAinv : MDiffAt ℝ (fun w => (A w)⁻¹) z := dA.inv (hAu z).ne_zero
  have dAB : MDiffAt ℝ (fun w => (A w)⁻¹ * B w) z := dAinv.mul dB
  have hP₁inv : MDiffAt ℂ (fun w => (P₁ w)⁻¹) z := hP₁h.inv (hP₁ z).ne_zero
  have hα : secondFundamental (fun w => (P₁ w)ᴴ * A w * P₁ w)
      (fun w => (P₁ w)ᴴ * (A w * X w + B w * P₂ w)) z =
      (P₁ z)⁻¹ * secondFundamental A B z * P₂ z := by
    rw [secondFundamental_eq_neg_mdbar, secondFundamental_eq_neg_mdbar, mdbar_congr hR,
      mdbar_mul (MDiffAt.toReal hP₁inv) ((MDiffAt.toReal hXh).add (dAB.mul (MDiffAt.toReal hP₂h))),
      mdbar_holomorphic hP₁inv, mdbar_add (MDiffAt.toReal hXh) (dAB.mul (MDiffAt.toReal hP₂h)),
      mdbar_holomorphic hXh, mdbar_mul dAB (MDiffAt.toReal hP₂h), mdbar_holomorphic hP₂h]
    simp [Matrix.mul_assoc]
  -- the new quotient metric
  have hS : quotientMetric ((P₁ z)ᴴ * A z * P₁ z) ((P₁ z)ᴴ * (A z * X z + B z * P₂ z))
      ((X z)ᴴ * A z * X z + (X z)ᴴ * B z * P₂ z + (P₂ z)ᴴ * (B z)ᴴ * X z +
        (P₂ z)ᴴ * D z * P₂ z) = (P₂ z)ᴴ * quotientMetric (A z) (B z) (D z) * P₂ z := by
    unfold quotientMetric
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_conjTranspose, hAH,
      Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      mul_nonsing_inv_cancel_left _ _ (hP₁ z), nonsing_inv_mul_cancel_left _ _ (hP₁H z),
      mul_nonsing_inv_cancel_left _ _ (hAu z), nonsing_inv_mul_cancel_left _ _ (hAu z)]
    abel
  rw [bc2Trace, bc2Trace, hα, hS, alphaStarAlpha, alphaStarAlpha, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev]
  set a := secondFundamental A B z
  set S := quotientMetric (A z) (B z) (D z)
  have e : (P₂ z)⁻¹ * (S⁻¹ * ((P₂ z)ᴴ)⁻¹) * ((P₁ z)⁻¹ * a * P₂ z)ᴴ *
      ((P₁ z)ᴴ * A z * P₁ z) * ((P₁ z)⁻¹ * a * P₂ z) =
      (P₂ z)⁻¹ * (S⁻¹ * aᴴ * A z * a * P₂ z) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (hP₁ z)]
    rw [conjTranspose_nonsing_inv, nonsing_inv_mul_cancel_left _ _ (hP₁H z),
      nonsing_inv_mul_cancel_left _ _ hP₂H]
  rw [e, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hP₂, Matrix.mul_one]

/-! ### The flag identity for forms, densities and integrals -/

section FlagForms

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

/-- The real density of `δ²` against `dx dy` (the integrand of `bottChernExponent`). -/
def bc2Integrand (A : ℂ → Matrix ι ι ℂ) (B : ℂ → Matrix ι κ ℂ) (D : ℂ → Matrix κ κ ℂ)
    (z : ℂ) : ℝ :=
  (delta2Density (alphaStarAlpha (A z) (quotientMetric (A z) (B z) (D z))
    (secondFundamental A B z))).re

theorem bottChernExponent_eq_integral (μ : Measure ℂ) (A : ℂ → Matrix ι ι ℂ)
    (B : ℂ → Matrix ι κ ℂ) (D : ℂ → Matrix κ κ ℂ) :
    bottChernExponent μ A B D = ∫ z, bc2Integrand A B D z ∂μ := rfl

theorem bc2Integrand_eq (A : ℂ → Matrix ι ι ℂ) (B : ℂ → Matrix ι κ ℂ)
    (D : ℂ → Matrix κ κ ℂ) (z : ℂ) :
    bc2Integrand A B D z = (-(1 / (Real.pi : ℂ)) * bc2Trace A B D z).re := by
  rw [bc2Integrand, delta2Density_eq]; rfl

namespace FlagGram

variable (G : FlagGram ι₁ ι₂ ι₃)

/-- **(10.1.1) transitivity for the forms `δ²`** (any curvatures in the transgression). -/
theorem delta2Coeff_flag (hG : ∀ w, (G.gram w).PosDef) {z : ℂ} (ha : MDiffAt ℝ G.a z)
    (hb : MDiffAt ℝ G.b z) (hc : MDiffAt ℝ G.c z) (hd : MDiffAt ℝ G.d z)
    (he : MDiffAt ℝ G.e z) (K₁ : Matrix ι₃ ι₃ ℂ) (K₂ : Matrix ι₂ ι₂ ℂ)
    (K₃ : Matrix (ι₂ ⊕ ι₃) (ι₂ ⊕ ι₃) ℂ) (K₄ : Matrix ι₃ ι₃ ℂ) :
    delta2Coeff K₁ (alphaStarAlpha (G.A₁₂ z) (quotientMetric (G.A₁₂ z) (G.B₃ z) (G.f z))
        (secondFundamental G.A₁₂ G.B₃ z)) +
      delta2Coeff K₂ (alphaStarAlpha (G.a z) (quotientMetric (G.a z) (G.b z) (G.d z))
        (secondFundamental G.a G.b z)) =
    delta2Coeff K₃ (alphaStarAlpha (G.a z) (quotientMetric (G.a z) (G.Brow z) (G.D₂₃ z))
        (secondFundamental G.a G.Brow z)) +
      delta2Coeff K₄ (alphaStarAlpha (G.s₂₂ z) (quotientMetric (G.s₂₂ z) (G.s₂₃ z) (G.s₃₃ z))
        (secondFundamental G.s₂₂ G.s₂₃ z)) := by
  have h := G.bc2Trace_flag hG ha hb hc hd he
  simp only [trTop, trBottom, trSub, trQuot, bc2Trace] at h
  simp only [delta2Coeff_eq, ← mul_add, h]

/-- The flag identity for the real densities. -/
theorem bc2Integrand_flag (hG : ∀ w, (G.gram w).PosDef) {z : ℂ} (ha : MDiffAt ℝ G.a z)
    (hb : MDiffAt ℝ G.b z) (hc : MDiffAt ℝ G.c z) (hd : MDiffAt ℝ G.d z)
    (he : MDiffAt ℝ G.e z) :
    bc2Integrand G.A₁₂ G.B₃ G.f z + bc2Integrand G.a G.b G.d z =
      bc2Integrand G.a G.Brow G.D₂₃ z + bc2Integrand G.s₂₂ G.s₂₃ G.s₃₃ z := by
  have h := G.bc2Trace_flag hG ha hb hc hd he
  simp only [trTop, trBottom, trSub, trQuot] at h
  simp only [bc2Integrand_eq, ← Complex.add_re, ← mul_add, h]

/-- **Degree-two Bott–Chern transitivity for the chart integrals** `∫ δ²`:
`∫δ²(E;E₂,E/E₂) + ∫δ²(E₂;E₁,E₂/E₁) = ∫δ²(E;E₁,Q) + ∫δ²(Q;E₂/E₁,E/E₂)`. -/
theorem bottChernExponent_flag (μ : Measure ℂ) (hG : ∀ w, (G.gram w).PosDef)
    (ha : ∀ z, MDiffAt ℝ G.a z) (hb : ∀ z, MDiffAt ℝ G.b z) (hc : ∀ z, MDiffAt ℝ G.c z)
    (hd : ∀ z, MDiffAt ℝ G.d z) (he : ∀ z, MDiffAt ℝ G.e z)
    (i₁ : Integrable (bc2Integrand G.A₁₂ G.B₃ G.f) μ)
    (i₂ : Integrable (bc2Integrand G.a G.b G.d) μ)
    (i₃ : Integrable (bc2Integrand G.a G.Brow G.D₂₃) μ)
    (i₄ : Integrable (bc2Integrand G.s₂₂ G.s₂₃ G.s₃₃) μ) :
    bottChernExponent μ G.A₁₂ G.B₃ G.f + bottChernExponent μ G.a G.b G.d =
      bottChernExponent μ G.a G.Brow G.D₂₃ + bottChernExponent μ G.s₂₂ G.s₂₃ G.s₃₃ := by
  simp only [bottChernExponent_eq_integral]
  rw [← integral_add i₁ i₂, ← integral_add i₃ i₄]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    G.bc2Integrand_flag hG (ha z) (hb z) (hc z) (hd z) (he z))

end FlagGram

end FlagForms

/-! ### 10.6: the Bott–Chern part of the special metric, rank two -/

section Special

variable {A : ℂ → Matrix ι ι ℂ} {B : ℂ → Matrix ι ι ℂ} {D : ℂ → Matrix ι ι ℂ}

/-- **Region `V` (split metric).** If `B ≡ 0` near `z`, the density vanishes at `z`. -/
theorem bc2Trace_split_local {A : ℂ → Matrix ι ι ℂ} {B : ℂ → Matrix ι κ ℂ}
    {D : ℂ → Matrix κ κ ℂ} {z : ℂ} (hB : ∀ᶠ w in 𝓝 z, B w = 0) : bc2Trace A B D z = 0 := by
  rw [bc2Trace_congr_eventually (Eventually.of_forall fun _ => rfl) hB
      (Eventually.of_forall fun _ => rfl), bc2Trace]
  have : secondFundamental A (fun _ => (0 : Matrix ι κ ℂ)) z = 0 := by
    ext i k; simp [secondFundamental, ArithCoh.Archimedean.localDbar]
  rw [this]; simp [alphaStarAlpha]

/-- **Region `U` (swap-invariant metric).** If near `z` the metric is invariant under the
interchange `ℓ ↔ m` of the frames of `L` and `M` (`A = D`, `B = Bᴴ`), the density of the
filtration by `L` (frame `(ℓ, m)`, blocks `(A, B, D)`) equals that of the filtration by `M`
(frame `(m, ℓ)`, blocks `(D, Bᴴ, A)`). -/
theorem bc2Trace_swap_local {z : ℂ} (hAD : ∀ᶠ w in 𝓝 z, A w = D w)
    (hB : ∀ᶠ w in 𝓝 z, (B w)ᴴ = B w) :
    bc2Trace A B D z = bc2Trace D (fun w => (B w)ᴴ) A z :=
  bc2Trace_congr_eventually hAD (hB.mono fun _ h => h.symm) (hAD.mono fun _ h => h.symm)

/-- **10.6, pointwise.** If near each point the metric is either split or swap-invariant (the
cover `X = U ∪ V`), the Bott–Chern densities of the two filtrations agree everywhere. -/
theorem bc2Integrand_special
    (hcover : ∀ z, (∀ᶠ w in 𝓝 z, B w = 0) ∨
      ((∀ᶠ w in 𝓝 z, A w = D w) ∧ ∀ᶠ w in 𝓝 z, (B w)ᴴ = B w)) (z : ℂ) :
    bc2Integrand A B D z = bc2Integrand D (fun w => (B w)ᴴ) A z := by
  rw [bc2Integrand_eq, bc2Integrand_eq]
  rcases hcover z with hV | ⟨hAD, hB⟩
  · rw [bc2Trace_split_local hV,
      bc2Trace_split_local (B := fun w => (B w)ᴴ) (hV.mono fun w h => by simp [h])]
  · rw [bc2Trace_swap_local hAD hB]

/-- **10.6, the Bott–Chern integrals.** For the special metric, `∫ δ²_L = ∫ δ²_M`. -/
theorem bottChernExponent_special (μ : Measure ℂ)
    (hcover : ∀ z, (∀ᶠ w in 𝓝 z, B w = 0) ∨
      ((∀ᶠ w in 𝓝 z, A w = D w) ∧ ∀ᶠ w in 𝓝 z, (B w)ᴴ = B w)) :
    bottChernExponent μ A B D = bottChernExponent μ D (fun w => (B w)ᴴ) A := by
  simp only [bottChernExponent_eq_integral]
  exact integral_congr_ae (Eventually.of_forall (bc2Integrand_special hcover))

end Special

end ArithCoh.Jorgenson.DeligneBottChern
