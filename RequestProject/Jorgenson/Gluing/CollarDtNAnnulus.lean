module

public import RequestProject.Jorgenson.Gluing.CollarDtNGluing
public import RequestProject.Jorgenson.Gluing.CollarDtNMode
public import RequestProject.Jorgenson.Gluing.CollarDtNTwoCircle

/-!
# `R = N_out + N_ann` with `N_ann` the explicit block-diagonal collar operator (B4b/B6)

For the two-circle cut `Σ = C₁ ⊔ C₂` (`CollarDtNTwoCircle`) with boundary space
`TwoCircleTraceSpace = ℓ²(ℤ) ⊕ ℓ²(ℤ)` (realified), boundary datum `φ = (φ₁, φ₂)`, the explicit
annulus quadratic form is (`annulusModeQuad τ μ L φ`)

  `Σ_n [ q_n(Re x₁ₙ, Re x₂ₙ) + q_n(Im x₁ₙ, Im x₂ₙ) ]`,   `xᵢₙ = φᵢₙ / √(max 1 |n+τ|)`,

`q_n = quad (spinAnnulusBlock (n+τ) μ L)`, `spinAnnulusBlock ν μ L = ¼ annulusDtN κ L + (ν/4)
diag(1,−1)`, `κ = √(ν² + 4μ)`, `L = log(r₀(C₂)/r₀(C₁))` the length of the flat annulus between
the circles. Here `xᵢₙ` is the value at `Cᵢ` of the cylinder-frame mode `g_{n+τ}` (the trace
coordinates of `NeckTraceMap` are `√(max 1 |n+τ|) · r₀^τ f̂ₙ(r₀) = √w · g_{n+τ}(log r₀)`).

* `ClosedSplitting.inner_R_eq_of_dirichlet`: for a closed form split along `Σ` into an
  (abstract) outside piece `F_out` and an annulus piece `F_ann`, if the annulus energy at
  parameter `μ` satisfies the **mode Dirichlet principle** for a quadratic form `Q`
  (`Q φ ≤ q_μ(w, w)` whenever `γ w = φ`, with equality for some `w`), then
  `⟪R(μ) φ, φ⟫ = ⟪N_out(μ) φ, φ⟫ + Q φ` and `⟪N_ann(μ) φ, φ⟫ = Q φ`.
* For the flat collar the per-mode Dirichlet principle with `Q = annulusModeQuad` is
  `spin_mode_energy_ge_complex` (lower bound for every `C¹` profile) and
  `spin_mode_energy_eq_block` (attained by `u'' = κ² u`), `CollarDtNMode`, combined with the
  identification of the AtlasPort collar energy with the flat-cylinder mode energy
  (`CollarDtNFlatLink.flatCollar_dbarDensity_cyl`, `…_scalarDensity_cyl`).
  Normalization: `N_ann` is `¼ ×` the flat-Laplacian blocks of `NSCylinderDtN` at `λ = 4μ`, plus
  the boundary twist term `(ν/4) diag(1, −1)`.
* `N_out(μ) = (F_out.toFormData μ).dtn` stays abstract.

**Mode mass bound (towards Hilbert–Schmidt, item 4).** `mode_mass_le`: the mode solution with
boundary values `(x, y)` has `∫₀ᴸ u² ≤ 9 (x² + y²)/κ` for `κ L ≥ 1`; in trace normalization a
unit boundary vector in mode `ν` has annulus `L²` mass `≤ 9 (1/w_ν) / κ_ν`, `w_ν = max 1 |ν|`;
for NS (`|ν| ≥ ½`, `κ_ν ≥ max(½, |ν|)`) this is `≤ 18 / w_ν²`, and `Σ_ν 1/w_ν²` converges
(`annulus_poisson_mass_summable`). Combining these into `Σ_ν ‖P_ann e_ν‖² < ∞` (the annulus part
of the Poisson operator is Hilbert–Schmidt) still needs the mode decomposition of `P` itself,
which is not done here.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Set MeasureTheory intervalIntegral
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

open Krein

/-! ### `R = N_out + N_ann` with `N_ann` given by a Dirichlet principle -/

section Abstract

variable {V B H Vo Va Ho Ha : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup Ha] [InnerProductSpace ℝ Ha] [CompleteSpace Ha]

/-- The annulus DtN quadratic form equals `Q` if `Q` satisfies the Dirichlet principle. -/
theorem inner_R_eq_of_dirichlet (Fa : ClosedForm Va B Ha) {t : ℝ} (ht : 0 < t) (Q : B → ℝ)
    (hle : ∀ φ (w : Va), Fa.γ w = φ → Q φ ≤ Fa.qt t w w)
    (hatt : ∀ φ, ∃ w : Va, Fa.γ w = φ ∧ Fa.qt t w w = Q φ) (φ : B) :
    ⟪Fa.R t φ, φ⟫_ℝ = Q φ := by
  rw [Fa.R_of_pos ht]
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw, he⟩ := hatt φ
    rw [← he]; exact inner_dtn_le (Fa.toFormData t ht) φ hw
  · rw [(Fa.toFormData t ht).inner_dtn]
    exact hle φ _ ((Fa.toFormData t ht).γ_ext φ)

/-- **`⟪R(μ) φ, φ⟫ = ⟪N_out(μ) φ, φ⟫ + Q φ`** for a splitting whose annulus piece obeys the
Dirichlet principle for `Q`. -/
theorem ClosedSplitting.inner_R_eq_of_dirichlet {F : ClosedForm V B H} {Fo : ClosedForm Vo B Ho}
    {Fa : ClosedForm Va B Ha} (X : ClosedSplitting F Fo Fa) {t : ℝ} (ht : 0 < t) (Q : B → ℝ)
    (hle : ∀ φ (w : Va), Fa.γ w = φ → Q φ ≤ Fa.qt t w w)
    (hatt : ∀ φ, ∃ w : Va, Fa.γ w = φ ∧ Fa.qt t w w = Q φ) (φ : B) :
    ⟪F.R t φ, φ⟫_ℝ = ⟪Fo.R t φ, φ⟫_ℝ + Q φ := by
  rw [X.R_eq ht, ContinuousLinearMap.add_apply, inner_add_left,
    CollarDtN.inner_R_eq_of_dirichlet Fa ht Q hle hatt φ]

end Abstract

/-! ### The explicit collar annulus form -/

/-- The mode value `φ / √(max 1 |n + τ|)` of a trace coordinate. -/
def modeValue (τ : ℝ) (φ : lp (fun _ : ℤ => ℂ) 2) (n : ℤ) : ℂ :=
  φ n / (Real.sqrt (traceWeight (n + τ)) : ℂ)

/-- **The explicit block-diagonal annulus quadratic form** on `TwoCircleTraceSpace`. -/
def annulusModeQuad (τ μ L : ℝ) (φ : TwoCircleTraceSpace) : ℝ :=
  ∑' n : ℤ,
    (quad (spinAnnulusBlock (n + τ) μ L) (modeValue τ (Realify.down φ.fst) n).re
        (modeValue τ (Realify.down φ.snd) n).re +
      quad (spinAnnulusBlock (n + τ) μ L) (modeValue τ (Realify.down φ.fst) n).im
        (modeValue τ (Realify.down φ.snd) n).im)

/-- `R(μ) = N_out(μ) + N_ann(μ)` with `N_ann` the explicit collar form, for the AtlasPort
two-circle closed form, given a splitting along the cut whose annulus piece satisfies the
collar mode Dirichlet principle at `μ`. -/
theorem twoCircle_inner_R_eq {Vo Va Ho Ha : Type*}
    [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
    [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
    [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
    [NormedAddCommGroup Ha] [InnerProductSpace ℝ Ha] [CompleteSpace Ha]
    {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : ArithCoh.Archimedean.AtlasPort.LineAtlas 𝔐}
    (P : ArithCoh.Archimedean.AtlasPort.ComplexFibreFiniteFramePartition 𝔛)
    (A : ArithCoh.Archimedean.AtlasPort.ComplexFibreSmoothAreaDensity 𝔛)
    (H : ArithCoh.Archimedean.AtlasPort.ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (T : TwoCircleCut 𝔛) {Fo : ClosedForm Vo TwoCircleTraceSpace Ho}
    {Fa : ClosedForm Va TwoCircleTraceSpace Ha}
    (X : ClosedSplitting (twoCircleClosedForm P A H T) Fo Fa) {μ : ℝ} (hμ : 0 < μ)
    (hle : ∀ φ (w : Va), Fa.γ w = φ →
      annulusModeQuad T.c₁.τ μ (Real.log (T.c₂.r₀ / T.c₁.r₀)) φ ≤ Fa.qt μ w w)
    (hatt : ∀ φ, ∃ w : Va, Fa.γ w = φ ∧
      Fa.qt μ w w = annulusModeQuad T.c₁.τ μ (Real.log (T.c₂.r₀ / T.c₁.r₀)) φ)
    (φ : TwoCircleTraceSpace) :
    ⟪(twoCircleClosedForm P A H T).R μ φ, φ⟫_ℝ =
      ⟪Fo.R μ φ, φ⟫_ℝ + annulusModeQuad T.c₁.τ μ (Real.log (T.c₂.r₀ / T.c₁.r₀)) φ :=
  X.inner_R_eq_of_dirichlet hμ _ hle hatt φ

/-! ### The mode mass bound (annulus part of the Poisson operator) -/

theorem quad_le_entrySum (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    quad M x y ≤ (∑ i, ∑ j, |M i j|) * (x ^ 2 + y ^ 2) := by
  simp only [quad, Fin.sum_univ_two]
  have a00 := abs_nonneg (M 0 0); have a01 := abs_nonneg (M 0 1)
  have a10 := abs_nonneg (M 1 0); have a11 := abs_nonneg (M 1 1)
  have b00 : M 0 0 * x ^ 2 ≤ |M 0 0| * (x ^ 2 + y ^ 2) := by
    nlinarith [le_abs_self (M 0 0), sq_nonneg x, sq_nonneg y]
  have b11 : M 1 1 * y ^ 2 ≤ |M 1 1| * (x ^ 2 + y ^ 2) := by
    nlinarith [le_abs_self (M 1 1), sq_nonneg x, sq_nonneg y]
  have hxy : |x * y| ≤ x ^ 2 + y ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
  have b01 : M 0 1 * (x * y) ≤ |M 0 1| * (x ^ 2 + y ^ 2) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxy a01)
  have b10 : M 1 0 * (x * y) ≤ |M 1 0| * (x ^ 2 + y ^ 2) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxy a10)
  nlinarith

/-- `quad (annulusDtN κ L) x y ≤ 9 κ (x² + y²)` for `κ L ≥ 1`. -/
theorem quad_annulusDtN_le_bound {κ L : ℝ} (hκ : 0 < κ) (hL : 1 ≤ κ * L) (x y : ℝ) :
    quad (annulusDtN κ L) x y ≤ 9 * κ * (x ^ 2 + y ^ 2) := by
  have hsplit : annulusDtN κ L =
      (annulusDtN κ L - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) + κ • 1 := by abel
  have hb := norm_annulusDtN_sub_le hκ hL
  have hE : Real.exp (-κ * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 := quad_le_entrySum (annulusDtN κ L - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x y
  have h2 : quad (κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x y = κ * (x ^ 2 + y ^ 2) := by
    rw [quad_smul]
    simp only [quad, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  rw [hsplit, quad_add, h2]
  have hs : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hb hs, mul_le_mul_of_nonneg_left hE hκ.le]

/-- **Mode mass bound**: the mode solution of `u'' = κ²u` has `∫₀ᴸ u² ≤ 9 (u(0)² + u(L)²)/κ`
for `κ L ≥ 1`. -/
theorem mode_mass_le {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hκL : 1 ≤ κ * L) {u u' : ℝ → ℝ}
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc 0 L, HasDerivAt u' (κ ^ 2 * u t) t) :
    ∫ t in (0 : ℝ)..L, u t ^ 2 ≤ 9 * (u 0 ^ 2 + u L ^ 2) / κ := by
  have he := mode_energy_eq_dtn hκ hL hu hu'
  have hb := quad_annulusDtN_le_bound hκ hκL (u 0) (u L)
  have huc := continuousOn_of_hasDerivAt hu
  have hu'c := continuousOn_of_hasDerivAt hu'
  have i1 : IntervalIntegrable (fun t => u' t ^ 2) volume 0 L :=
    (hu'c.pow 2).intervalIntegrable_of_Icc hL.le
  have i2 : IntervalIntegrable (fun t => κ ^ 2 * u t ^ 2) volume 0 L :=
    (continuousOn_const.mul (huc.pow 2)).intervalIntegrable_of_Icc hL.le
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at he
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..L, u' t ^ 2 := integral_nonneg hL.le fun t _ => sq_nonneg _
  rw [le_div_iff₀ hκ]
  have : κ ^ 2 * ∫ t in (0 : ℝ)..L, u t ^ 2 ≤ 9 * κ * (u 0 ^ 2 + u L ^ 2) := by linarith
  have hm : 0 ≤ ∫ t in (0 : ℝ)..L, u t ^ 2 := integral_nonneg hL.le fun t _ => sq_nonneg _
  nlinarith

/-- The summability behind the Hilbert–Schmidt bound: `Σ_n 1/w_{n+τ}²` converges for
`0 ≤ τ ≤ 1`, `w_ν = max 1 |ν|` (the per-mode annulus mass weights are `≤ 18/w_ν²` for NS). -/
theorem annulus_poisson_mass_summable (τ : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    Summable fun n : ℤ => 1 / (traceWeight (n + τ) * traceWeight (n + τ)) := by
  -- `max 1 |n+τ| ≥ max 1 (|n| - 1) ≥ (1 + |n|)/3`
  have hlow : ∀ n : ℤ, (1 + |(n : ℝ)|) / 3 ≤ traceWeight (n + τ) := by
    intro n
    unfold traceWeight
    have : |(n : ℝ)| - 1 ≤ |(n : ℝ) + τ| := by
      have := abs_sub_abs_le_abs_sub ((n : ℝ) + τ) τ
      have h2 := abs_sub (((n : ℝ) + τ)) τ
      rw [add_sub_cancel_right] at h2
      rw [abs_of_nonneg hτ] at h2
      linarith
    rcases le_total |(n : ℝ)| 2 with h | h
    · have := le_max_left 1 |(n : ℝ) + τ|; linarith
    · have := le_max_right 1 |(n : ℝ) + τ|; linarith
  have hnat : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hs0 : Summable fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 2 := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine hnat.congr fun n => ?_
      simp only [Int.cast_natCast, Nat.abs_cast]; ring
    · refine hnat.congr fun n => ?_
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]; ring
  have hs : Summable fun n : ℤ => (9 : ℝ) * (1 / (1 + |(n : ℝ)|) ^ 2) := hs0.mul_left _
  refine Summable.of_nonneg_of_le (fun n => by
    have := traceWeight_pos ((n : ℝ) + τ); positivity) (fun n => ?_) hs
  have h1 := hlow n
  have hp : 0 < (1 + |(n : ℝ)|) / 3 := by positivity
  rw [one_div_le (by have := traceWeight_pos ((n : ℝ) + τ); positivity) (by positivity)]
  have e : 1 / (9 * (1 / (1 + |(n : ℝ)|) ^ 2)) = ((1 + |(n : ℝ)|) / 3) * ((1 + |(n : ℝ)|) / 3) := by
    field_simp; ring
  rw [e]
  exact mul_le_mul h1 h1 hp.le (traceWeight_pos _).le

end ArithCoh.Jorgenson.Gluing.CollarDtN
