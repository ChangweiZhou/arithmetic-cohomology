module

public import RequestProject.Jorgenson.JoLu.ScalarFourGate
public import RequestProject.Jorgenson.JoLu.ScalarZeroModes
public import RequestProject.Jorgenson.JoLu.ScalarSplit

/-!
# R3e, 4-mode constant block: the `m → ∞` input `hlim` of `ScalarFour.toSchurBlockData`

For the zero-mode data `scalarConstZeroModes4 D` (connected surfaces; masses = areas):

* **`half_altMass_eq`**: `½ Σ± (log m₀ + log m₁) = scalarLogVolDD p D.Lcap m` **exactly**
  (`m₀ = m₁ = vol`, the signs of `Σ±` (`F₁ +, F₀ −, C₁ −, C₀ +`) are those of `scalarLogVolDD`);
* **`hlim_iff`**: hence `hlim ↔ Σ± log Δᵢ(0⁺) + ℓ m → 0`;
* `a_eq`, `b_eq`, **`T_eq`**: the boundary values of `u₀ = 1`, `u₁ = i·1` are `(1,1,0,0)`,
  `(0,0,1,1)` on all four forms, so the adapted basis is the universal `T₀`;
  `ψ₁ = γ*(e₁ − e₀)`, `ψ₃ = γ*(e₃ − e₂)` (real resp. imaginary constant "circle 1 minus
  circle 0");
* **`Δ_eq_constGram`**: `Δ(λ) = constGram (ntdMat4 F constVec4 λ)`, the `2×2` Gram determinant
  of `g = e₁ − e₀`, `h = e₃ − e₂` for the Neumann-to-Dirichlet form `⟪·, R(λ)⁻¹ ·⟫` — a purely
  **trace-level** (DtN) quantity; **`tendsto_constGram`**: `constGram → Δ(0⁺)` as `λ → 0⁺`;
* the per-member residual **`ScalarConstNeckResidual D`**: `log Δ(0⁺)(F_{i,m}) −
  log Δ(0⁺)(C_{i,m}) → 0` for both members (fibre vs. capped base of the *same* member);
* **`ScalarConstNeckResidual.of_rel`**: the residual from a uniform-in-small-`λ` relative bound
  `|G_F(λ) − G_C(λ)| ≤ ε_m G_C(λ)`, `ε_m → 0`, on the trace-level Gram determinants
  (`abs_Δ0_sub_le`, `tendsto_log_sub_log_of_rel`);
* **`hlim_of_neckResidual`**: `hlim` from the residual and `ℓ m → 0`;
  **`hlim_iff_of_neckResidual`**: under the residual and `ℓ m → ℓinf`, `hlim ↔ ℓinf = 0`: the
  large-`λ` limits must satisfy `ℓinf = 0`;
* **`toSchurBlockData_of_neckResidual`**, **`hzero_of_neckResidual`**.

Heuristics for the residual (not formalized): at the matched radii both cut circles are the
boundary circles `|z| = r₀`, `|w| = r₀` of the common exterior `X°`. In the fibre the
complement of the cut is `X°` ⊔ the flat neck (length `ℓ_m → ∞`), whose `n = 0` DtN block is
`(2π/ℓ_m) [[1,−1],[−1,1]]`; in the capped base it is `X°` ⊔ two caps, whose `n = 0` DtN block
vanishes at `λ = 0` (dead ends). So the λ→0 resistance between the circles is
`r_{X°} ∥ (ℓ_m/2π)` resp. `r_{X°}`, and `Δ(0⁺)_F / Δ(0⁺)_C → 1`.
-/

@[expose] public noncomputable section

open Set Filter Topology InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarLim

open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.JoLu.ScalarFour
open ArithCoh.Jorgenson.JoLu.ScalarZero ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarSchurGate
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS


/-! ### An elementary limit -/

/-- If `|x m − y m| ≤ ε m · y m` with `x, y > 0` and `ε m → 0`, then `log x m − log y m → 0`. -/
theorem tendsto_log_sub_log_of_rel {x y ε : ℕ → ℝ} (hx : ∀ m, 0 < x m) (hy : ∀ m, 0 < y m)
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ m, |x m - y m| ≤ ε m * y m) :
    Tendsto (fun m => Real.log (x m) - Real.log (y m)) atTop (𝓝 0) := by
  have hq : Tendsto (fun m => x m / y m) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hε
    rw [Real.norm_eq_abs, div_sub_one (hy m).ne', abs_div, abs_of_pos (hy m),
      div_le_iff₀ (hy m)]
    exact h m
  have hlog := ((Real.continuousAt_log one_ne_zero).tendsto).comp hq
  rw [Real.log_one] at hlog
  refine hlog.congr fun m => ?_
  simp only [Function.comp_apply]
  rw [Real.log_div (hx m).ne' (hy m).ne']

/-! ### Abstract: the trace-level Gram determinant -/

/-- The universal adapted basis `T₀` for `a = (1,1,0,0)`, `b = (0,0,1,1)`. -/
def T₀ : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, -1, 1]

/-- **The constant Gram determinant** of `g = e₁ − e₀`, `h = e₃ − e₂` for a `4×4` matrix `M`
(intended: `M = ⟪eᵢ, R(λ)⁻¹ eⱼ⟫`): with `G = T₀ M T₀ᵀ`, `G₁₁ G₃₃ − G₁₃ G₃₁`. -/
def constGram (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (T₀ * M * T₀.transpose) 1 1 * (T₀ * M * T₀.transpose) 3 3 -
    (T₀ * M * T₀.transpose) 1 3 * (T₀ * M * T₀.transpose) 3 1

/-- `constGram` written out: `⟪g, M g⟫ ⟪h, M h⟫ − ⟪g, M h⟫ ⟪h, M g⟫`. -/
theorem constGram_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    constGram M = (M 0 0 - M 0 1 - M 1 0 + M 1 1) * (M 2 2 - M 2 3 - M 3 2 + M 3 3) -
      (M 0 2 - M 0 3 - M 1 2 + M 1 3) * (M 2 0 - M 2 1 - M 3 0 + M 3 1) := by
  simp [constGram, T₀, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply,
    Matrix.vecMul, dotProduct]
  ring

section Abstract

variable {V B W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {F : ClosedForm V B W} {e : Fin 4 → B} (Y : ZeroModeData4 F e)

/-- If the boundary values are `a = (1,1,0,0)`, `b = (0,0,1,1)`, then `T = T₀`. -/
theorem T_eq_T₀ (ha : ∀ k, Y.a k = if k.val < 2 then 1 else 0)
    (hb : ∀ k, Y.b k = if k.val < 2 then 0 else 1) : Y.T = T₀ := by
  have h0 := ha 0; have h1 := ha 1; have h2 := hb 2; have h3 := hb 3
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have h3' : Y.b 3 = 1 := by simpa using h3
  rw [ZeroModeData4.T, h0, h1, h2, h3', T₀]

/-- **`Δ(λ)` is the trace-level constant Gram determinant** (when `T = T₀`). -/
theorem Δ_eq_constGram (hT : Y.T = T₀) {lam : ℝ} (hlam : 0 < lam) :
    Y.Δ lam = constGram (ntdMat4 F e hlam) := by
  have hg := Y.gram_eq hlam
  rw [hT] at hg
  rw [ZeroModeData4.Δ, dif_pos hlam, constGram, hg]
  simp [Matrix.add_apply, Matrix.diagonal]

/-- `constGram (⟪eᵢ, R(λ)⁻¹ eⱼ⟫) → Δ(0⁺)` as `λ → 0⁺`. -/
theorem tendsto_constGram (hT : Y.T = T₀) :
    Tendsto (fun lam => if h : 0 < lam then constGram (ntdMat4 F e h) else 0) (𝓝[>] 0)
      (𝓝 Y.Δ0) := by
  refine Y.tendsto_Δ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [dif_pos hlam, Δ_eq_constGram Y hT hlam]

/-- Relative closeness of the constant Gram determinants near `λ = 0` passes to `Δ(0⁺)`. -/
theorem abs_Δ0_sub_le {V' B' W' : Type*}
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
    [NormedAddCommGroup B'] [InnerProductSpace ℝ B'] [CompleteSpace B']
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']
    {F' : ClosedForm V' B' W'} {e' : Fin 4 → B'} (Y' : ZeroModeData4 F' e')
    (hT : Y.T = T₀) (hT' : Y'.T = T₀) {c : ℝ}
    (h : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ hlam : 0 < lam,
      |constGram (ntdMat4 F e hlam) - constGram (ntdMat4 F' e' hlam)| ≤
        c * constGram (ntdMat4 F' e' hlam)) :
    |Y.Δ0 - Y'.Δ0| ≤ c * Y'.Δ0 := by
  have hl := ((tendsto_constGram Y hT).sub (tendsto_constGram Y' hT')).abs.sub
    ((tendsto_constGram Y' hT').const_mul c)
  have hle : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      |(if h : 0 < lam then constGram (ntdMat4 F e h) else 0) -
        (if h : 0 < lam then constGram (ntdMat4 F' e' h) else 0)| -
        c * (if h : 0 < lam then constGram (ntdMat4 F' e' h) else 0) ≤ 0 := by
    filter_upwards [h, self_mem_nhdsWithin] with lam hb (hlam : 0 < lam)
    rw [dif_pos hlam, dif_pos hlam]
    linarith [hb hlam]
  have := le_of_tendsto hl hle
  linarith

end Abstract


/-! ### The boundary values of `u₀ = 1`, `u₁ = i·1` on an AtlasPort scalar form -/

section Atlas

open ArithCoh.Archimedean.AtlasPort ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.SpectralInputs ArithCoh.Jorgenson.Gluing.CollarDtN

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (h𝔛 : IsScalarAtlas 𝔛)
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (c₁ c₂ : NeckCircle 𝔛) (h₁ : c₁.τ = 0) (h₂ : c₂.τ = 0)
  (γ₂ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] TwoCircleTraceSpace)
  (hγ₂ : Function.Surjective γ₂)
  (hfst : ∀ u, (γ₂ u).fst = neckTraceReal c₁ P A H u)
  (hsnd : ∀ u, (γ₂ u).snd = neckTraceReal c₂ P A H u)
  {s : ℝ} {hs : 0 < s} (S : KreinSpectralInputs (atlasClosedForm 𝔛 P A H γ₂ hγ₂) s hs)
  (hS : 0 < S.ℓ 2)

theorem atlasZeroModeData4_T [Nonempty 𝔐] :
    (atlasZeroModeData4 h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hγ₂ hfst hsnd S hS).T = T₀ :=
  T_eq_T₀ _ (fun k => inner_constVec4_zeroU₀ h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hfst hsnd k)
    (fun k => inner_constVec4_zeroU₁ h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hfst hsnd k)

end Atlas

/-! ### The pair -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}

/-- `½ ((x₁ + x₁) − (x₀ + x₀) − (y₁ + y₁) + (y₀ + y₀)) = x₁ − x₀ − (y₁ − y₀)`. -/
theorem half_alt_double (x₁ x₀ y₁ y₀ : ℝ) :
    (1 / 2) * ((x₁ + x₁) - (x₀ + x₀) - (y₁ + y₁) + (y₀ + y₀)) = x₁ - x₀ - (y₁ - y₀) := by
  ring

variable (D : ScalarCutData p) [ConnectedSpace X₁] [ConnectedSpace X₀]

theorem mass_Y₁ (m : ℕ) :
    ((scalarConstZeroModes4 D).Y₁ m).mass₀ = flatVol₁ p m ∧
      ((scalarConstZeroModes4 D).Y₁ m).mass₁ = flatVol₁ p m :=
  ⟨scalarConstZeroModes4_mass₀_Y₁ D m,
    ((scalarConstZeroModes4_mass D m).1.symm).trans (scalarConstZeroModes4_mass₀_Y₁ D m)⟩

theorem mass_Y₀ (m : ℕ) :
    ((scalarConstZeroModes4 D).Y₀ m).mass₀ = flatVol₀ p m ∧
      ((scalarConstZeroModes4 D).Y₀ m).mass₁ = flatVol₀ p m :=
  ⟨scalarConstZeroModes4_mass₀_Y₀ D m,
    ((scalarConstZeroModes4_mass D m).2.1.symm).trans (scalarConstZeroModes4_mass₀_Y₀ D m)⟩

theorem mass_Y₁' (m : ℕ) :
    ((scalarConstZeroModes4 D).Y₁' m).mass₀ = mcapVol₁ p (D.Lcap m) ∧
      ((scalarConstZeroModes4 D).Y₁' m).mass₁ = mcapVol₁ p (D.Lcap m) :=
  ⟨scalarConstZeroModes4_mass₀_Y₁' D m,
    ((scalarConstZeroModes4_mass D m).2.2.1.symm).trans (scalarConstZeroModes4_mass₀_Y₁' D m)⟩

theorem mass_Y₀' (m : ℕ) :
    ((scalarConstZeroModes4 D).Y₀' m).mass₀ = mcapVol₀ p (D.Lcap m) ∧
      ((scalarConstZeroModes4 D).Y₀' m).mass₁ = mcapVol₀ p (D.Lcap m) :=
  ⟨scalarConstZeroModes4_mass₀_Y₀' D m,
    ((scalarConstZeroModes4_mass D m).2.2.2.symm).trans (scalarConstZeroModes4_mass₀_Y₀' D m)⟩

/-- **The mass part of `hlim` is exactly the log-volume double difference.** -/
theorem half_altMass_eq (m : ℕ) :
    (1 / 2) * ((Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₁) +
        (Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₁)) =
      scalarLogVolDD p D.Lcap m := by
  rw [(mass_Y₁ D m).1, (mass_Y₁ D m).2, (mass_Y₀ D m).1, (mass_Y₀ D m).2, (mass_Y₁' D m).1,
    (mass_Y₁' D m).2, (mass_Y₀' D m).1, (mass_Y₀' D m).2, half_alt_double]
  rfl

/-- `Σ± log Δᵢ(0⁺)` of `scalarConstZeroModes4 D`. -/
def altLogΔ0 (m : ℕ) : ℝ :=
  Real.log ((scalarConstZeroModes4 D).Y₁ m).Δ0 - Real.log ((scalarConstZeroModes4 D).Y₀ m).Δ0 -
    Real.log ((scalarConstZeroModes4 D).Y₁' m).Δ0 + Real.log ((scalarConstZeroModes4 D).Y₀' m).Δ0

/-- The `hlim` expression of `toSchurBlockData` is `−½ (Σ± log Δᵢ(0⁺) + ℓ m)`. -/
theorem hlim_expr_eq (ℓ : ℕ → ℝ) (m : ℕ) :
    (1 / 2) * (((Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₁) +
        (Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₁)) -
      (Real.log ((scalarConstZeroModes4 D).Y₁ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₀ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₁' m).Δ0 +
        Real.log ((scalarConstZeroModes4 D).Y₀' m).Δ0) - ℓ m) - scalarLogVolDD p D.Lcap m =
      -(1 / 2) * (altLogΔ0 D m + ℓ m) := by
  have h := half_altMass_eq D m
  unfold altLogΔ0
  linear_combination h

/-- **`hlim` of `toSchurBlockData` for `scalarConstZeroModes4 D`** is equivalent to
`Σ± log Δᵢ(0⁺) + ℓ m → 0`. -/
theorem hlim_iff (ℓ : ℕ → ℝ) :
    Tendsto (fun m => (1 / 2) * (((Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₁) +
        (Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₁)) -
      (Real.log ((scalarConstZeroModes4 D).Y₁ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₀ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₁' m).Δ0 +
        Real.log ((scalarConstZeroModes4 D).Y₀' m).Δ0) - ℓ m) - scalarLogVolDD p D.Lcap m)
      atTop (𝓝 0) ↔
    Tendsto (fun m => altLogΔ0 D m + ℓ m) atTop (𝓝 0) := by
  simp_rw [hlim_expr_eq D ℓ]
  constructor
  · intro h
    have := h.const_mul (-2)
    simp only [mul_zero] at this
    refine this.congr fun m => ?_
    ring
  · intro h
    have := h.const_mul (-(1 / 2))
    simpa using this

/-! ### `T = T₀` on the four forms -/

theorem T_Y₁ (m : ℕ) : ((scalarConstZeroModes4 D).Y₁ m).T = T₀ :=
  atlasZeroModeData4_T _ _ _ _ _ _ rfl rfl _ _ (twoTrace_fst _ _ _ _) (twoTrace_snd _ _ _ _) _ _
theorem T_Y₀ (m : ℕ) : ((scalarConstZeroModes4 D).Y₀ m).T = T₀ :=
  atlasZeroModeData4_T _ _ _ _ _ _ rfl rfl _ _ (twoTrace_fst _ _ _ _) (twoTrace_snd _ _ _ _) _ _
theorem T_Y₁' (m : ℕ) : ((scalarConstZeroModes4 D).Y₁' m).T = T₀ :=
  atlasZeroModeData4_T _ _ _ _ _ _ rfl rfl _ _ (tcTrace_fst _ _ _ _) (tcTrace_snd _ _ _ _) _ _
theorem T_Y₀' (m : ℕ) : ((scalarConstZeroModes4 D).Y₀' m).T = T₀ :=
  atlasZeroModeData4_T _ _ _ _ _ _ rfl rfl _ _ (tcTrace_fst _ _ _ _) (tcTrace_snd _ _ _ _) _ _

/-- **`Δ(0⁺)` of the fibre form `F₁ m` is the λ→0⁺ limit of the trace-level constant Gram
determinant** of `⟪eᵢ, R_{F₁ m}(λ)⁻¹ eⱼ⟫` (similarly for `F₀`, `C₁`, `C₀`). -/
theorem tendsto_constGram_F₁ (m : ℕ) :
    Tendsto (fun lam => if h : 0 < lam then constGram (ntdMat4 (D.F₁ m) constVec4 h) else 0)
      (𝓝[>] 0) (𝓝 ((scalarConstZeroModes4 D).Y₁ m).Δ0) :=
  tendsto_constGram _ (T_Y₁ D m)

theorem tendsto_constGram_F₀ (m : ℕ) :
    Tendsto (fun lam => if h : 0 < lam then constGram (ntdMat4 (D.F₀ m) constVec4 h) else 0)
      (𝓝[>] 0) (𝓝 ((scalarConstZeroModes4 D).Y₀ m).Δ0) :=
  tendsto_constGram _ (T_Y₀ D m)

theorem tendsto_constGram_C₁ (m : ℕ) :
    Tendsto (fun lam => if h : 0 < lam then constGram (ntdMat4 (D.C₁ m) constVec4 h) else 0)
      (𝓝[>] 0) (𝓝 ((scalarConstZeroModes4 D).Y₁' m).Δ0) :=
  tendsto_constGram _ (T_Y₁' D m)

theorem tendsto_constGram_C₀ (m : ℕ) :
    Tendsto (fun lam => if h : 0 < lam then constGram (ntdMat4 (D.C₀ m) constVec4 h) else 0)
      (𝓝[>] 0) (𝓝 ((scalarConstZeroModes4 D).Y₀' m).Δ0) :=
  tendsto_constGram _ (T_Y₀' D m)

/-! ### The per-member residual and `hlim` -/

/-- **Residual (R3e, constant block, `m → ∞`)**: for each member, the λ→0⁺ constant Gram
determinant `Δ(0⁺)` of the fibre and of the capped base have the same logarithm in the limit
(fibre: `X°` ∥ the flat neck of length `ℓ_m → ∞`; capped: `X°` with two dead-end caps). -/
structure ScalarConstNeckResidual : Prop where
  h₁ : Tendsto (fun m => Real.log ((scalarConstZeroModes4 D).Y₁ m).Δ0 -
    Real.log ((scalarConstZeroModes4 D).Y₁' m).Δ0) atTop (𝓝 0)
  h₀ : Tendsto (fun m => Real.log ((scalarConstZeroModes4 D).Y₀ m).Δ0 -
    Real.log ((scalarConstZeroModes4 D).Y₀' m).Δ0) atTop (𝓝 0)

/-- **The residual from uniform relative closeness of the trace-level constant Gram
determinants near `λ = 0`**: if, for each member, `|G_F(λ) − G_C(λ)| ≤ ε_m G_C(λ)` for all small
`λ > 0` (with `G = constGram ⟪eᵢ, R(λ)⁻¹ eⱼ⟫`), and `ε_m → 0`, then the residual holds. -/
theorem ScalarConstNeckResidual.of_rel {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h₁ : ∀ m, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ hlam : 0 < lam,
      |constGram (ntdMat4 (D.F₁ m) constVec4 hlam) - constGram (ntdMat4 (D.C₁ m) constVec4 hlam)|
        ≤ ε m * constGram (ntdMat4 (D.C₁ m) constVec4 hlam))
    (h₀ : ∀ m, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ hlam : 0 < lam,
      |constGram (ntdMat4 (D.F₀ m) constVec4 hlam) - constGram (ntdMat4 (D.C₀ m) constVec4 hlam)|
        ≤ ε m * constGram (ntdMat4 (D.C₀ m) constVec4 hlam)) :
    ScalarConstNeckResidual D where
  h₁ := tendsto_log_sub_log_of_rel (fun m => ((scalarConstZeroModes4 D).Y₁ m).Δ0_pos
      orthonormal_constVec4) (fun m => ((scalarConstZeroModes4 D).Y₁' m).Δ0_pos
      orthonormal_constVec4) hε
    (fun m => abs_Δ0_sub_le _ _ (T_Y₁ D m) (T_Y₁' D m) (h₁ m))
  h₀ := tendsto_log_sub_log_of_rel (fun m => ((scalarConstZeroModes4 D).Y₀ m).Δ0_pos
      orthonormal_constVec4) (fun m => ((scalarConstZeroModes4 D).Y₀' m).Δ0_pos
      orthonormal_constVec4) hε
    (fun m => abs_Δ0_sub_le _ _ (T_Y₀ D m) (T_Y₀' D m) (h₀ m))

theorem altLogΔ0_eq (m : ℕ) :
    altLogΔ0 D m = (Real.log ((scalarConstZeroModes4 D).Y₁ m).Δ0 -
      Real.log ((scalarConstZeroModes4 D).Y₁' m).Δ0) -
      (Real.log ((scalarConstZeroModes4 D).Y₀ m).Δ0 -
      Real.log ((scalarConstZeroModes4 D).Y₀' m).Δ0) := by
  unfold altLogΔ0; ring

theorem ScalarConstNeckResidual.tendsto_altLogΔ0 {D : ScalarCutData p}
    (R : ScalarConstNeckResidual D) : Tendsto (altLogΔ0 D) atTop (𝓝 0) := by
  have h := R.h₁.sub R.h₀
  rw [sub_zero] at h
  exact h.congr fun m => (altLogΔ0_eq D m).symm

/-- Under the residual and `ℓ m → ℓinf`: `Σ± log Δᵢ(0⁺) + ℓ m → ℓinf`. -/
theorem ScalarConstNeckResidual.tendsto_add {D : ScalarCutData p}
    (R : ScalarConstNeckResidual D) {ℓ : ℕ → ℝ} {ℓinf : ℝ} (hℓ : Tendsto ℓ atTop (𝓝 ℓinf)) :
    Tendsto (fun m => altLogΔ0 D m + ℓ m) atTop (𝓝 ℓinf) := by
  simpa using R.tendsto_altLogΔ0.add hℓ

/-- **`hlim` from the per-member residual and `ℓ m → 0`.** -/
theorem hlim_of_neckResidual (R : ScalarConstNeckResidual D) {ℓ : ℕ → ℝ}
    (hℓ : Tendsto ℓ atTop (𝓝 0)) :
    Tendsto (fun m => (1 / 2) * (((Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₁) +
        (Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₁)) -
      (Real.log ((scalarConstZeroModes4 D).Y₁ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₀ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₁' m).Δ0 +
        Real.log ((scalarConstZeroModes4 D).Y₀' m).Δ0) - ℓ m) - scalarLogVolDD p D.Lcap m)
      atTop (𝓝 0) :=
  (hlim_iff D ℓ).2 (R.tendsto_add hℓ)

/-- **What `ℓinf` must be**: under the per-member residual and `ℓ m → ℓinf`, `hlim ↔ ℓinf = 0`. -/
theorem hlim_iff_of_neckResidual (R : ScalarConstNeckResidual D) {ℓ : ℕ → ℝ} {ℓinf : ℝ}
    (hℓ : Tendsto ℓ atTop (𝓝 ℓinf)) :
    Tendsto (fun m => (1 / 2) * (((Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀ m).mass₁) -
        (Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₁' m).mass₁) +
        (Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₀ +
          Real.log ((scalarConstZeroModes4 D).Y₀' m).mass₁)) -
      (Real.log ((scalarConstZeroModes4 D).Y₁ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₀ m).Δ0 -
        Real.log ((scalarConstZeroModes4 D).Y₁' m).Δ0 +
        Real.log ((scalarConstZeroModes4 D).Y₀' m).Δ0) - ℓ m) - scalarLogVolDD p D.Lcap m)
      atTop (𝓝 0) ↔ ℓinf = 0 := by
  rw [hlim_iff D ℓ]
  constructor
  · intro h
    exact tendsto_nhds_unique (R.tendsto_add hℓ) h
  · rintro rfl
    exact R.tendsto_add hℓ

/-- **`SchurBlockData` of the 4-mode constant block** with `hlim` discharged from the
per-member residual and `ℓ m → 0`. -/
def toSchurBlockData_of_neckResidual (R : ScalarConstNeckResidual D)
    (hχ : ∀ m, MeasureTheory.IntegrableOn ((scalarConstFrames4 D).χ₄ m) (Ioi 0)) (ℓ : ℕ → ℝ)
    (hinf : ∀ m, Tendsto (altLog ((scalarConstFrames4 D).d₁ m) ((scalarConstFrames4 D).d₀ m)
      ((scalarConstFrames4 D).d₁' m) ((scalarConstFrames4 D).d₀' m)) atTop (𝓝 (ℓ m)))
    (hℓ : Tendsto ℓ atTop (𝓝 0)) :
    ScalarSchurGate.SchurBlockData p D.Lcap (scalarConstFrames4 D).χ₄ :=
  (scalarConstZeroModes4 D).toSchurBlockData hχ ℓ hinf (hlim_of_neckResidual D R hℓ)

/-- **`hzero` of the scalar pair residuals** from the per-member residual and `ℓ m → 0`. -/
theorem hzero_of_neckResidual (R : ScalarConstNeckResidual D)
    (hχ : ∀ m, MeasureTheory.IntegrableOn ((scalarConstFrames4 D).χ₄ m) (Ioi 0)) (ℓ : ℕ → ℝ)
    (hinf : ∀ m, Tendsto (altLog ((scalarConstFrames4 D).d₁ m) ((scalarConstFrames4 D).d₀ m)
      ((scalarConstFrames4 D).d₁' m) ((scalarConstFrames4 D).d₀' m)) atTop (𝓝 (ℓ m)))
    (hℓ : Tendsto ℓ atTop (𝓝 0)) :
    Tendsto (fun m => -(1 / 2) * (∫ lam in Ioi 0, (scalarConstFrames4 D).χ₄ m lam) -
      scalarLogVolDD p D.Lcap m) atTop (𝓝 0) :=
  (scalarConstZeroModes4 D).hzero hχ ℓ hinf (hlim_of_neckResidual D R hℓ)

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarLim
