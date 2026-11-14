module

public import RequestProject.Jorgenson.JoLu.ScalarInfCore
public import RequestProject.Jorgenson.JoLu.ScalarCmpPair

/-!
# R3e, 4-mode constant block: the inputs `hinf` (with `ℓ = 0`) and `hχ` of `toSchurBlockData`

**`hinf`, `ℓ m = 0`.** For a fibre/capped pair `(F_f, F_c)` of scalar forms with a unitary `U`
preserving the constants, `C⊥`-coercivity of `R_c` and `λ² ‖R_f(λ) − U R_c(λ) U⁻¹‖ → 0`
(**`ScalarInfPair F_f F_c`**), `log det s_f(λ) − log det s_c(λ) → 0` at the 4 constant modes
(`ScalarInfPair.tendsto_log_sub`, from `ScalarInfCore.tendsto_log_frameSchurDet_sub`). Hence
for every `m` the alternating sum `Σ± log det sᵢ = (log d₁ − log d₁') − (log d₀ − log d₀')`
tends to `0` (**`hinf_zero`**): the local (half-cylinder) parts of the fibre and capped DtN maps
at the cut circles agree, so the large-`λ` limit is `ℓ m = 0`.

`ScalarInfPair.ofCmpData` builds the pair from the committed `ScalarCmpData` (splitting `hX`,
unitary `U`, coercivity `hcc`) and one residual, the **full** (not `C⊥`-compressed) rate

  `λ² ‖2π annulusDtNOp 0 λ ℓ − U N(λ) U⁻¹‖ → 0`   (`λ → ∞`, `ℓ`, `N` fixed),

i.e. the twist-`0` annulus and the cap-pair DtN agree (up to `U`) to order `o(λ⁻²)` on all
modes, including the constants `n = 0` (where `κ₀ = √(4λ) → ∞`). On `C⊥` this is exponentially
small by `ScalarCmpAnnulus` and the field `ha` (cap half); the remaining part is the `n = 0`
block of the annulus and of the cap pair against the half-cylinder.

**`hχ`.** `χ₄ m` is a sum of derivatives, hence measurable; `Ψ₄ m = Φ m − χ₄ m` on `(0, ∞)`;
so `Φ m` integrable and `|Ψ₄ m| ≤ g` (`g` integrable) give `Ψ₄ m` and then `χ₄ m` integrable
(**`hχ_of_majorant`**). The majorant `g = perpMajorant (perpK c) M₀ D₀` for **every** `m` comes
from `ScalarCmpData` of both members (**`abs_Ψ₄_le_of_cmp`**), giving **`hχ_of_cmp`**.

**`toSchurBlockData_inf`**: `SchurBlockData p D.Lcap χ₄` from the zero-mode data, the
`ScalarInfPair`s, the `ScalarCmpData`, `Φ`-integrability and the `m → ∞` limit with `ℓ = 0`.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarInf

open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.GluingAssembly ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarSchurOpGate
open ArithCoh.Jorgenson.JoLu.ScalarSchurGate ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.JoLu.ScalarHS ArithCoh.Jorgenson.JoLu.ScalarCmp
open ArithCoh.Jorgenson.JoLu.ScalarFour
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair

/-! ### The two frames of the four real constants -/

theorem constVec4_eq (k : Fin 4) : constVec4 k = constFrame (Equiv.swap 1 2 k) := by
  fin_cases k <;> rfl

theorem proj_comp_equiv {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [CompleteSpace B] {ι : Type*} [Fintype ι] (e : ι → B) (σ : ι ≃ ι) :
    proj (fun i => e (σ i)) = proj e := by
  ext v
  rw [proj_apply, proj_apply]
  exact Equiv.sum_comp σ (fun i => ⟪e i, v⟫ • e i)

/-- `constVec4` and `constFrame` span the same space. -/
theorem proj_constVec4 : proj constVec4 = proj constFrame := by
  have : constVec4 = fun k => constFrame (Equiv.swap 1 2 k) := funext constVec4_eq
  rw [this, proj_comp_equiv]

/-! ### `ScalarInfPair` -/

section Pair

variable {V H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **Large-`λ` comparison data of a fibre/capped pair**: a unitary `U` preserving the
constants, `C⊥`-coercivity of `R_c` for large `λ`, and `λ² ‖R_f(λ) − U R_c(λ) U⁻¹‖ → 0`. -/
structure ScalarInfPair (Ff : ClosedForm V TwoCircleTraceSpace H)
    (Fc : ClosedForm V' TwoCircleTraceSpace H') where
  U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace
  hU : conjL U (proj constFrame) = proj constFrame
  c : ℝ
  hc : 0 < c
  hcc : ∀ᶠ t in atTop, ∀ φ, proj constFrame φ = 0 → c * ‖φ‖ ^ 2 ≤ ⟪Fc.R t φ, φ⟫
  hE : Tendsto (fun t => t ^ 2 * ‖Ff.R t - conjL U (Fc.R t)‖) atTop (𝓝 0)

namespace ScalarInfPair

variable {Ff : ClosedForm V TwoCircleTraceSpace H} {Fc : ClosedForm V' TwoCircleTraceSpace H'}

/-- **`log det s_f − log det s_c → 0`** at the four constant modes. -/
theorem tendsto_log_sub (P : ScalarInfPair Ff Fc) :
    Tendsto (fun t => Real.log (frameSchurDet Ff constVec4 t) -
      Real.log (frameSchurDet Fc constVec4 t)) atTop (𝓝 0) :=
  tendsto_log_frameSchurDet_sub Ff Fc orthonormal_constVec4 P.U
    (by rw [proj_constVec4]; exact P.hU) P.hc
    (P.hcc.mono fun t h φ hφ => h φ (by rwa [← proj_constVec4])) P.hE

/-- **`ScalarInfPair` from `ScalarCmpData`** and the full annulus/cap-pair rate. -/
def ofCmpData {ℓ T D c M : ℝ} (Z : ScalarCmpData Ff Fc ℓ T D c M) (hc : 0 < c)
    (hrate : Tendsto (fun t => t ^ 2 * ‖(2 * π) • annulusDtNOp 0 t ℓ - conjL Z.U (Z.N t)‖)
      atTop (𝓝 0)) : ScalarInfPair Ff Fc where
  U := Z.U
  hU := Z.hU
  c := c
  hc := hc
  hcc := (eventually_gt_atTop 0).mono fun t ht => Z.hcc t ht
  hE := hrate.congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h := Z.hX t ht
    rw [conjL_sub, sub_eq_sub_iff_sub_eq_sub] at h
    rw [h])

end ScalarInfPair

end Pair

/-! ### `hinf` with `ℓ = 0`, and `hχ` -/

section Cut

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} {D : ScalarCutData p}

/-- **`hinf` with `ℓ m = 0`**: the large-`λ` limit of `Σ± log det sᵢ` at the four constant
modes vanishes, given large-`λ` comparison data of both members. -/
theorem hinf_zero (P₁ : ∀ m, ScalarInfPair (D.F₁ m) (D.C₁ m))
    (P₀ : ∀ m, ScalarInfPair (D.F₀ m) (D.C₀ m)) (m : ℕ) :
    Tendsto (altLog ((scalarConstFrames4 D).d₁ m) ((scalarConstFrames4 D).d₀ m)
      ((scalarConstFrames4 D).d₁' m) ((scalarConstFrames4 D).d₀' m)) atTop (𝓝 0) := by
  have h := ((P₁ m).tendsto_log_sub).sub ((P₀ m).tendsto_log_sub)
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  simp only [altLog, ScalarSchurFrames4.d₁, ScalarSchurFrames4.d₀, ScalarSchurFrames4.d₁',
    ScalarSchurFrames4.d₀', scalarConstFrames4]
  ring

/-- `χ₄ m` is measurable (a sum of derivatives). -/
theorem measurable_χ₄ (Z : ScalarSchurFrames4 D) (m : ℕ) : Measurable (Z.χ₄ m) := by
  unfold ScalarSchurFrames4.χ₄ frameLogDetDeriv
  exact (((measurable_deriv _).sub (measurable_deriv _)).sub (measurable_deriv _)).add
    (measurable_deriv _)

/-- **`hχ` from `Φ`-integrability and an integrable majorant of `Ψ₄`**, for every `m`. -/
theorem hχ_of_majorant (Z : ScalarSchurFrames4 D) (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ m, ∀ lam ∈ Ioi (0 : ℝ), |Z.Ψ₄ m lam| ≤ g lam) :
    ∀ m, IntegrableOn (Z.χ₄ m) (Ioi 0) := by
  refine Z.hχi_of hΦ fun m => ?_
  have hmeas : AEStronglyMeasurable (Z.Ψ₄ m) (volume.restrict (Ioi 0)) := by
    refine ((hΦ m).aestronglyMeasurable.sub
      (measurable_χ₄ Z m).aestronglyMeasurable).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => ?_
    simp only [Pi.sub_apply]
    rw [Z.hsplit m lam hlam]; ring
  refine Integrable.mono' hg hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => ?_
  rw [Real.norm_eq_abs]
  exact hb m lam hlam

/-- `Ψ₄` of the `constVec4` frames is `framePsi` of `constFrame` (fibre) and `U⁻¹ ∘ constFrame`
(capped), for any unitaries preserving the constants. -/
theorem Ψ₄_eq_framePsi (U₁ U₀ : ℕ → TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace)
    (hU₁ : ∀ m, conjL (U₁ m) (proj constFrame) = proj constFrame)
    (hU₀ : ∀ m, conjL (U₀ m) (proj constFrame) = proj constFrame) (m : ℕ) (lam : ℝ) :
    (scalarConstFrames4 D).Ψ₄ m lam = framePsi D constFrames constFrames
      (fun m i => (U₁ m).symm (constFrame i)) (fun m i => (U₀ m).symm (constFrame i)) m lam := by
  unfold ScalarSchurFrames4.Ψ₄ framePsi
  simp only [scalarConstFrames4, constFrames]
  rw [frameTrace_congr (D.F₁ m) proj_constVec4 lam, frameTrace_congr (D.F₀ m) proj_constVec4 lam,
    frameTrace_congr (D.C₁ m) (proj_constVec4.trans (proj_symm_constFrame (U₁ m) (hU₁ m)).symm),
    frameTrace_congr (D.C₀ m) (proj_constVec4.trans (proj_symm_constFrame (U₀ m) (hU₀ m)).symm)]

set_option maxHeartbeats 4000000 in
/-- **The majorant of `Ψ₄` for every `m`** from `ScalarCmpData` of both members. -/
theorem abs_Ψ₄_le_of_cmp (ℓ T : ℕ → ℝ) {c M₀ D₀ : ℝ} (hc : 0 < c) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀)
    (hℓ : ∀ m, 8 ≤ ℓ m) (hT : ∀ m, 4 ≤ T m)
    (Z₁ : ∀ m, ScalarCmpData (D.F₁ m) (D.C₁ m) (ℓ m) (T m) D₀ c M₀)
    (Z₀ : ∀ m, ScalarCmpData (D.F₀ m) (D.C₀ m) (ℓ m) (T m) D₀ c M₀) :
    ∀ m, ∀ lam ∈ Ioi (0 : ℝ),
      |(scalarConstFrames4 D).Ψ₄ m lam| ≤ perpMajorant (perpK c) M₀ D₀ lam := by
  intro m lam hlam
  have hK := perpK_nonneg hc
  rw [Ψ₄_eq_framePsi (fun m => (Z₁ m).U) (fun m => (Z₀ m).U) (fun m => (Z₁ m).hU)
    (fun m => (Z₀ m).hU)]
  have hb := abs_framePsi_le D constFrames constFrames (fun m i => (Z₁ m).U.symm (constFrame i))
    (fun m i => (Z₀ m).U.symm (constFrame i)) (fun _ => constFrame_orthonormal)
    (fun _ => constFrame_orthonormal) (fun m => orthonormal_symm_constFrame (Z₁ m).U)
    (fun m => orthonormal_symm_constFrame (Z₀ m).U) (fun _ _ => perpK c) (fun _ _ => M₀)
    (fun m lam => capPairA (ℓ m) (T m) lam) (fun m lam => derivDecay (ℓ m) (T m) D₀ lam)
    (fun m lam hlam => (Z₁ m).framePerpComparison (hℓ m) hc hlam)
    (fun m lam hlam => (Z₀ m).framePerpComparison (hℓ m) hc hlam) m lam hlam
  refine hb.trans ?_
  have hlam' : 0 < lam := hlam
  have hπ := Real.pi_pos
  set K₀ := perpK c
  set k := K₀ ^ 2 * M₀ * (64 * π) + K₀ * (16 * π * (320 + 16 * D₀)) with hk
  have hk0 : 0 ≤ k := by positivity
  set φ := (1 + Real.sqrt (4 * lam)) * Real.exp (-Real.sqrt (4 * lam)) with hφ
  have h1 := comparison_le_of_bounds hK le_rfl hM le_rfl (capPairA_nonneg _ _ _)
    (capPairA_le_profile (lam := lam) (hℓ m) (hT m)) (derivDecay_nonneg _ _ lam hD)
    (derivDecay_le (D := D₀) (lam := lam) (hℓ m) (hT m) hD)
  have h2 := sqrtProfile_le hlam'
  have e : 2 * (K₀ ^ 2 * M₀ * (64 * π * φ) + K₀ * (16 * π * (320 + 16 * D₀) * φ)) =
      2 * k * φ := by rw [hk]; ring
  rw [e] at h1
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * k)
  calc 2 * k * φ ≤ 2 * k * (2 * (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) *
        Real.exp (-(2 * Real.sqrt lam))) := this
    _ = perpMajorant K₀ M₀ D₀ lam := by rw [perpMajorant, ← hk]; ring

/-- **`hχ` from `ScalarCmpData`** of both members (for every `m`) and `Φ`-integrability. -/
theorem hχ_of_cmp (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (ℓ T : ℕ → ℝ) {c M₀ D₀ : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀) (hℓ : ∀ m, 8 ≤ ℓ m) (hT : ∀ m, 4 ≤ T m)
    (Z₁ : ∀ m, ScalarCmpData (D.F₁ m) (D.C₁ m) (ℓ m) (T m) D₀ c M₀)
    (Z₀ : ∀ m, ScalarCmpData (D.F₀ m) (D.C₀ m) (ℓ m) (T m) D₀ c M₀) :
    ∀ m, IntegrableOn ((scalarConstFrames4 D).χ₄ m) (Ioi 0) :=
  hχ_of_majorant (scalarConstFrames4 D) hΦ (integrableOn_perpMajorant (perpK c) M₀ D₀)
    (abs_Ψ₄_le_of_cmp ℓ T hc hM hD hℓ hT Z₁ Z₀)

/-- **`ScalarInfPair`s of both members from `ScalarCmpData`** and the full rates. -/
def infPairs₁ (ℓ T : ℕ → ℝ) {c M₀ D₀ : ℝ} (hc : 0 < c)
    (Z₁ : ∀ m, ScalarCmpData (D.F₁ m) (D.C₁ m) (ℓ m) (T m) D₀ c M₀)
    (hrate₁ : ∀ m, Tendsto (fun t => t ^ 2 *
      ‖(2 * π) • annulusDtNOp 0 t (ℓ m) - conjL (Z₁ m).U ((Z₁ m).N t)‖) atTop (𝓝 0)) :
    ∀ m, ScalarInfPair (D.F₁ m) (D.C₁ m) := fun m => ScalarInfPair.ofCmpData (Z₁ m) hc (hrate₁ m)

def infPairs₀ (ℓ T : ℕ → ℝ) {c M₀ D₀ : ℝ} (hc : 0 < c)
    (Z₀ : ∀ m, ScalarCmpData (D.F₀ m) (D.C₀ m) (ℓ m) (T m) D₀ c M₀)
    (hrate₀ : ∀ m, Tendsto (fun t => t ^ 2 *
      ‖(2 * π) • annulusDtNOp 0 t (ℓ m) - conjL (Z₀ m).U ((Z₀ m).N t)‖) atTop (𝓝 0)) :
    ∀ m, ScalarInfPair (D.F₀ m) (D.C₀ m) := fun m => ScalarInfPair.ofCmpData (Z₀ m) hc (hrate₀ m)

namespace ScalarConstZeroModes4

variable (Y : ScalarConstZeroModes4 D)

/-- **`SchurBlockData` with `ℓ = 0`**: `hinf` from the `ScalarCmpData` and the full rates,
`hχ` from `ScalarCmpData` and `Φ`-integrability. Remaining: the `m → ∞` limit. -/
def toSchurBlockDataInf (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (ℓ T : ℕ → ℝ)
    {c M₀ D₀ : ℝ} (hc : 0 < c) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀) (hℓ : ∀ m, 8 ≤ ℓ m)
    (hT : ∀ m, 4 ≤ T m)
    (Z₁ : ∀ m, ScalarCmpData (D.F₁ m) (D.C₁ m) (ℓ m) (T m) D₀ c M₀)
    (Z₀ : ∀ m, ScalarCmpData (D.F₀ m) (D.C₀ m) (ℓ m) (T m) D₀ c M₀)
    (hrate₁ : ∀ m, Tendsto (fun t => t ^ 2 *
      ‖(2 * π) • annulusDtNOp 0 t (ℓ m) - conjL (Z₁ m).U ((Z₁ m).N t)‖) atTop (𝓝 0))
    (hrate₀ : ∀ m, Tendsto (fun t => t ^ 2 *
      ‖(2 * π) • annulusDtNOp 0 t (ℓ m) - conjL (Z₀ m).U ((Z₀ m).N t)‖) atTop (𝓝 0))
    (hlim : Tendsto (fun m => (1 / 2) * (((Real.log (Y.Y₁ m).mass₀ + Real.log (Y.Y₁ m).mass₁) -
        (Real.log (Y.Y₀ m).mass₀ + Real.log (Y.Y₀ m).mass₁) -
        (Real.log (Y.Y₁' m).mass₀ + Real.log (Y.Y₁' m).mass₁) +
        (Real.log (Y.Y₀' m).mass₀ + Real.log (Y.Y₀' m).mass₁)) -
      (Real.log (Y.Y₁ m).Δ0 - Real.log (Y.Y₀ m).Δ0 - Real.log (Y.Y₁' m).Δ0 +
        Real.log (Y.Y₀' m).Δ0)) - scalarLogVolDD p D.Lcap m) atTop (𝓝 0)) :
    SchurBlockData p D.Lcap (scalarConstFrames4 D).χ₄ :=
  Y.toSchurBlockData (hχ_of_cmp hΦ ℓ T hc hM hD hℓ hT Z₁ Z₀) (fun _ => 0)
    (hinf_zero (infPairs₁ ℓ T hc Z₁ hrate₁) (infPairs₀ ℓ T hc Z₀ hrate₀))
    (hlim.congr fun m => by rw [sub_zero])

end ScalarConstZeroModes4

end Cut

end ArithCoh.Jorgenson.JoLu.ScalarInf
