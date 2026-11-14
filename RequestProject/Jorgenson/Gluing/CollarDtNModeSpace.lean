module

public import RequestProject.Jorgenson.Gluing.KerForm
public import RequestProject.Jorgenson.Gluing.CollarDtNAnnulusPieceObstruction

/-!
# The annulus energy space `Va` and its DtN operator `2π • annulusDtNOp` (gluing route, B4b/B6)

The repair of `CollarDtNAnnulusPieceObstruction`: the collar annulus piece is a `KerClosedForm`
(coercive only on `ker γ`, `KerForm`), not a `ClosedForm`.

**The space.** `cylSub τ L` is the real vector space of triples `(G, G_s, G_θ)` in the regularity
class `CylinderC1 τ a b` on some open strip `(a, b) ⊃ [0, L]` (`CylAdm`) whose boundary trace
sequences `traceSeq τ G 0`, `traceSeq τ G L` (`√w_{n+τ} · gₙ(0)`, `√w_{n+τ} · gₙ(L)`, the trace
coordinates of `NeckTraceMap`) are in `ℓ²` — which is automatic (`memℓp_traceSeq`, Parseval for
`G` and `G_θ = Σ i(n+τ) gₙ e^{i(n+τ)θ}`, `cylMode_θ`), so `cylSub τ L` is **all** admissible
triples (`mem_cylSub_iff`). On it:

* `qBil`: the polarized ∂̄-energy `¼ ∫₀ᴸ ∫_{-π}^{π} ⟪G_s + iG_θ, H_s + iH_θ⟫`;
* `mBil`: the `L²` mass `∫₀ᴸ ∫_{-π}^{π} ⟪G, H⟫`;
* `γD`: the two boundary traces into `TwoCircleTraceSpace`.

`Va τ L` is the **closure of the graph** `G ↦ (G, G, γ G)` in
`K = Ĥ_q ⊕ Ĥ_m ⊕ TwoCircleTraceSpace` (`Ĥ_q`, `Ĥ_m` the Hilbert completions of `cylSub` for
`qBil`, `mBil`, `PosForm.Hilb`). Its norm is the form norm
`‖u‖² = q(u,u) + m(u,u) + ‖γ u‖²` (`norm_sq_Φ`), equivalent to the `H¹` norm of the annulus.
The ∂̄-form, the mass form and the trace are the three components (`qVa`, `mVa`, `γVa`); for a
section `G`, `qVa + μ mVa = cylEnergy μ L` (`qt_Φ`, **no** `2π`: `cylEnergy` is the AtlasPort
energy, `collar_qt_eq_cylEnergy`).

**Results** (`0 < L`):
* `annulusKerClosedForm τ hL : KerClosedForm (Va τ L) TwoCircleTraceSpace` (`q ≥ 0`, `m ≥ 0`,
  `‖u‖² = q + m` on `ker γ`; `γ` surjective by `surjective_of_approx` and the explicit
  minimizers of `CollarDtNFourierAttain` with the bound `cylEnergy = 2π Q ≤ 4π C ‖φ‖²`);
* **`annulusKerClosedForm_R`**: `(annulusKerClosedForm τ hL).R μ = (2 * π) • annulusDtNOp τ μ L`
  for every `μ > 0`. Proof: `dtn_eq_of_dense_dirichlet`, with the lower bound
  `2π annulusModeQuad (γ u) ≤ q_μ(u,u)` on the graph (`annulusModeQuad_le_cylEnergy`) extended to
  the closure (`continuous_annulusModeQuad`), and attainment on the dense set of Fourier truncations
  (`annulusModeQuad_twoTrunc_isLeast`, `tendsto_twoTrunc`);
* `annulus_not_isCoercive`: consistency with the obstruction, `q_μ` is **not** coercive on `Va`;
* `R_eq_add_two_pi_annulusDtNOp`: for a `KerClosedSplitting` of a `ClosedForm` `F` with annulus piece
  `annulusKerClosedForm τ hL`, `F.R μ = Fo.R μ + (2π) • annulusDtNOp τ μ L` (non-vacuous).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open Set Filter Topology MeasureTheory intervalIntegral
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.NeckTrace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Pre-Hilbert spaces from nonnegative symmetric bilinear forms -/

/-- A nonnegative symmetric bilinear form on a real vector space. -/
structure PosForm (M : Type*) [AddCommGroup M] [Module ℝ M] where
  /-- The form. -/
  b : LinearMap.BilinForm ℝ M
  symm : ∀ x y, b x y = b y x
  nonneg : ∀ x, 0 ≤ b x x

namespace PosForm

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (P : PosForm M)

/-- `M` with the pre-inner product `P.b`. -/
def Space (_P : PosForm M) : Type _ := M

instance : AddCommGroup P.Space := inferInstanceAs (AddCommGroup M)

instance : Module ℝ P.Space := inferInstanceAs (Module ℝ M)

/-- The pre-inner-product core. -/
def core : PreInnerProductSpace.Core ℝ P.Space where
  inner x y := P.b x y
  conj_inner_symm x y := by simp [P.symm]
  re_inner_nonneg x := P.nonneg x
  add_left x y z := LinearMap.map_add₂ P.b x y z
  smul_left x y r := by simp

instance : SeminormedAddCommGroup P.Space :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ P.Space _ _ _ P.core

instance : InnerProductSpace ℝ P.Space := InnerProductSpace.ofCore P.core

/-- Into the synonym. -/
def toSpace : M →ₗ[ℝ] P.Space := LinearMap.id

theorem inner_toSpace (x y : M) : ⟪P.toSpace x, P.toSpace y⟫_ℝ = P.b x y := rfl

/-- The Hilbert completion. -/
def Hilb : Type _ := UniformSpace.Completion P.Space

instance instNACGHilb : NormedAddCommGroup P.Hilb :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion P.Space))
instance instIPSHilb : InnerProductSpace ℝ P.Hilb :=
  inferInstanceAs (InnerProductSpace ℝ (UniformSpace.Completion P.Space))
instance instCSHilb : CompleteSpace P.Hilb :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion P.Space))

/-- The canonical map into the Hilbert completion. -/
def emb : M →ₗ[ℝ] P.Hilb :=
  (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := P.Space)).toLinearMap ∘ₗ P.toSpace

theorem inner_emb (x y : M) : ⟪P.emb x, P.emb y⟫_ℝ = P.b x y :=
  UniformSpace.Completion.inner_coe (𝕜 := ℝ) (E := P.Space) x y

theorem norm_emb_sq (x : M) : ‖P.emb x‖ ^ 2 = P.b x x := by
  rw [← real_inner_self_eq_norm_sq, inner_emb]

end PosForm


/-! ### Algebra of the regularity class -/

section CylAlg

variable {τ a b : ℝ} {G Gs Gθ H Hs Hθ : ℝ → ℝ → ℂ}

theorem CylinderC1.mono (hG : CylinderC1 τ a b G Gs Gθ) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    CylinderC1 τ a' b' G Gs Gθ := by
  have hs : Ioo a' b' ×ˢ (univ : Set ℝ) ⊆ Ioo a b ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo ha hb) subset_rfl
  have hm : ∀ s ∈ Ioo a' b', s ∈ Ioo a b := fun s h => Ioo_subset_Ioo ha hb h
  exact ⟨hG.cont.mono hs, hG.cont_s.mono hs, hG.cont_θ.mono hs,
    fun s h => hG.deriv_s s (hm s h), fun s h => hG.deriv_θ s (hm s h),
    fun s h => hG.twist s (hm s h)⟩

theorem CylinderC1.add (hG : CylinderC1 τ a b G Gs Gθ) (hH : CylinderC1 τ a b H Hs Hθ) :
    CylinderC1 τ a b (G + H) (Gs + Hs) (Gθ + Hθ) where
  cont := hG.cont.add hH.cont
  cont_s := hG.cont_s.add hH.cont_s
  cont_θ := hG.cont_θ.add hH.cont_θ
  deriv_s s hs θ := (hG.deriv_s s hs θ).add (hH.deriv_s s hs θ)
  deriv_θ s hs θ := (hG.deriv_θ s hs θ).add (hH.deriv_θ s hs θ)
  twist s hs := by
    simp only [Pi.add_apply]
    rw [hG.twist s hs, hH.twist s hs]; ring

theorem CylinderC1.smul (hG : CylinderC1 τ a b G Gs Gθ) (c : ℝ) :
    CylinderC1 τ a b (c • G) (c • Gs) (c • Gθ) where
  cont := hG.cont.const_smul c
  cont_s := hG.cont_s.const_smul c
  cont_θ := hG.cont_θ.const_smul c
  deriv_s s hs θ := (hG.deriv_s s hs θ).const_smul c
  deriv_θ s hs θ := (hG.deriv_θ s hs θ).const_smul c
  twist s hs := by
    simp only [Pi.smul_apply, Complex.real_smul]
    rw [hG.twist s hs]; ring

theorem cylinderC1_zero (τ a b : ℝ) : CylinderC1 τ a b 0 0 0 where
  cont := continuousOn_const
  cont_s := continuousOn_const
  cont_θ := continuousOn_const
  deriv_s _ _ _ := hasDerivAt_const _ _
  deriv_θ _ _ _ := hasDerivAt_const _ _
  twist _ _ := by simp

/-- `cylMode` is additive (at a point of the strip). -/
theorem cylMode_add (hG : CylinderC1 τ a b G Gs Gθ) (hH : CylinderC1 τ a b H Hs Hθ) (n : ℤ)
    {s : ℝ} (hs : s ∈ Ioo a b) : cylMode τ (G + H) n s = cylMode τ G n s + cylMode τ H n s := by
  have hu := continuous_untwist τ
  have e : (fun θ => untwist τ θ * (G + H) s θ) =
      fun θ => untwist τ θ * G s θ + untwist τ θ * H s θ := by
    funext θ; simp only [Pi.add_apply]; ring
  rw [cylMode, e]
  exact fourierCoeffOn_add' (k₁ := fun θ => untwist τ θ * G s θ)
    (k₂ := fun θ => untwist τ θ * H s θ) (hu.mul (continuous_slice hG.cont hs))
    (hu.mul (continuous_slice hH.cont hs)) n

/-- `cylMode` is real-homogeneous. -/
theorem cylMode_smul (c : ℝ) (n : ℤ) (s : ℝ) :
    cylMode τ (c • G) n s = (c : ℂ) * cylMode τ G n s := by
  have e : (fun θ => untwist τ θ * (c • G) s θ) = fun θ => (c : ℂ) * (untwist τ θ * G s θ) := by
    funext θ; simp only [Pi.smul_apply, Complex.real_smul]; ring
  rw [cylMode, e, fourierCoeffOn_const_mul']
  rfl

theorem cylMode_zero (n : ℤ) (s : ℝ) : cylMode τ 0 n s = 0 := by
  have e : (fun θ => untwist τ θ * (0 : ℝ → ℝ → ℂ) s θ) = fun _ => (0 : ℂ) := by
    funext θ; simp
  rw [cylMode, e, fourierCoeffOn_zero_fun]

end CylAlg

/-! ### Integrals over the rectangle `(0, L] × [-π, π]` -/

/-- `∫_{(0,L]} ∫_{-π}^{π} ⟪X, Y⟫_ℝ`. -/
def rectPair (L : ℝ) (X Y : ℝ → ℝ → ℂ) : ℝ :=
  ∫ s in Ioc 0 L, ∫ θ in -π..π, ⟪X s θ, Y s θ⟫_ℝ

theorem Icc_subset_Ioo_strip {a b L : ℝ} (ha : a < 0) (hb : L < b) : Icc 0 L ⊆ Ioo a b :=
  fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem integrableOn_rect {f : ℝ → ℝ → ℝ} {a b L : ℝ} (ha : a < 0) (hb : L < b)
    (hf : ContinuousOn (Function.uncurry f) (Ioo a b ×ˢ univ)) :
    IntegrableOn (fun s => ∫ θ in -π..π, f s θ) (Ioc 0 L) :=
  (((continuousOn_intervalIntegral_param hf (-π) π).mono
    (Icc_subset_Ioo_strip ha hb)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem continuousOn_inner_uncurry {X Y : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)}
    (hX : ContinuousOn (Function.uncurry X) U) (hY : ContinuousOn (Function.uncurry Y) U) :
    ContinuousOn (Function.uncurry fun s θ => ⟪X s θ, Y s θ⟫_ℝ) U :=
  hX.inner hY

theorem rectPair_add_left {a b L : ℝ} (ha : a < 0) (hb : L < b) {X X' Y : ℝ → ℝ → ℂ}
    (hX : ContinuousOn (Function.uncurry X) (Ioo a b ×ˢ univ))
    (hX' : ContinuousOn (Function.uncurry X') (Ioo a b ×ˢ univ))
    (hY : ContinuousOn (Function.uncurry Y) (Ioo a b ×ˢ univ)) :
    rectPair L (X + X') Y = rectPair L X Y + rectPair L X' Y := by
  unfold rectPair
  have hsub := Icc_subset_Ioo_strip ha hb
  have h : EqOn (fun s => ∫ θ in -π..π, ⟪(X + X') s θ, Y s θ⟫_ℝ)
      (fun s => (∫ θ in -π..π, ⟪X s θ, Y s θ⟫_ℝ) + ∫ θ in -π..π, ⟪X' s θ, Y s θ⟫_ℝ) (Ioc 0 L) := by
    intro s hs
    have hs' := hsub (Ioc_subset_Icc_self hs)
    simp only [Pi.add_apply, inner_add_left]
    exact intervalIntegral.integral_add
      ((continuous_slice (continuousOn_inner_uncurry hX hY) hs').intervalIntegrable _ _)
      ((continuous_slice (continuousOn_inner_uncurry hX' hY) hs').intervalIntegrable _ _)
  rw [setIntegral_congr_fun measurableSet_Ioc h, integral_add
    (integrableOn_rect ha hb (continuousOn_inner_uncurry hX hY))
    (integrableOn_rect ha hb (continuousOn_inner_uncurry hX' hY))]

theorem rectPair_smul_left (L c : ℝ) (X Y : ℝ → ℝ → ℂ) :
    rectPair L (c • X) Y = c * rectPair L X Y := by
  unfold rectPair
  simp only [Pi.smul_apply, real_inner_smul_left, intervalIntegral.integral_const_mul]
  exact integral_const_mul c _

theorem rectPair_comm (L : ℝ) (X Y : ℝ → ℝ → ℂ) : rectPair L X Y = rectPair L Y X := by
  unfold rectPair; simp only [real_inner_comm]

theorem rectPair_self_nonneg (L : ℝ) (X : ℝ → ℝ → ℂ) : 0 ≤ rectPair L X X :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ =>
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => real_inner_self_nonneg

theorem rectPair_self (L : ℝ) (X : ℝ → ℝ → ℂ) :
    rectPair L X X = ∫ s in Ioc 0 L, ∫ θ in -π..π, ‖X s θ‖ ^ 2 := by
  unfold rectPair; simp only [real_inner_self_eq_norm_sq]

/-! ### The space of admissible annulus sections -/

/-- Triples `(G, G_s, G_θ)`. -/
abbrev CylTriple : Type := (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ)

/-- Admissibility: `CylinderC1` on an open strip containing `0` and `L`. -/
def CylAdm (τ L : ℝ) (p : CylTriple) : Prop :=
  ∃ a b : ℝ, a < 0 ∧ a < L ∧ 0 < b ∧ L < b ∧ CylinderC1 τ a b p.1 p.2.1 p.2.2

theorem CylAdm.common {τ L : ℝ} {p p' : CylTriple} (hp : CylAdm τ L p) (hp' : CylAdm τ L p') :
    ∃ a b : ℝ, a < 0 ∧ a < L ∧ 0 < b ∧ L < b ∧ CylinderC1 τ a b p.1 p.2.1 p.2.2 ∧
      CylinderC1 τ a b p'.1 p'.2.1 p'.2.2 := by
  obtain ⟨a, b, h1, h2, h3, h4, hG⟩ := hp
  obtain ⟨a', b', h1', h2', h3', h4', hG'⟩ := hp'
  exact ⟨max a a', min b b', max_lt h1 h1', max_lt h2 h2', lt_min h3 h3', lt_min h4 h4',
    hG.mono (le_max_left _ _) (min_le_left _ _), hG'.mono (le_max_right _ _) (min_le_right _ _)⟩

/-- The trace sequence `n ↦ √w_{n+τ} · gₙ(s)` at the circle `s`. -/
def traceSeq (τ : ℝ) (G : ℝ → ℝ → ℂ) (s : ℝ) (n : ℤ) : ℂ :=
  (Real.sqrt (traceWeight (n + τ)) : ℂ) * cylMode τ G n s

theorem traceSeq_add {τ a b : ℝ} {G Gs Gθ H Hs Hθ : ℝ → ℝ → ℂ} (hG : CylinderC1 τ a b G Gs Gθ)
    (hH : CylinderC1 τ a b H Hs Hθ) {s : ℝ} (hs : s ∈ Ioo a b) :
    traceSeq τ (G + H) s = traceSeq τ G s + traceSeq τ H s := by
  funext n; simp only [traceSeq, Pi.add_apply, cylMode_add hG hH n hs]; ring

theorem traceSeq_smul (τ c : ℝ) (G : ℝ → ℝ → ℂ) (s : ℝ) :
    traceSeq τ (c • G) s = (c : ℂ) • traceSeq τ G s := by
  funext n; simp only [traceSeq, Pi.smul_apply, cylMode_smul, smul_eq_mul]; ring

theorem traceSeq_zero (τ s : ℝ) : traceSeq τ 0 s = 0 := by
  funext n; simp [traceSeq, cylMode_zero]

/-- **The `θ`-derivative in modes**: `(G_θ)ₙ = i (n + τ) gₙ` (integration by parts with the
twist). -/
theorem cylMode_θ {τ a b : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 τ a b G Gs Gθ) {s : ℝ}
    (hs : s ∈ Ioo a b) (n : ℤ) :
    cylMode τ Gθ n s = ((n : ℂ) * Complex.I + (τ : ℂ) * Complex.I) * cylMode τ G n s := by
  have hGc := continuous_slice hG.cont hs
  have hGθc := continuous_slice hG.cont_θ hs
  have hu := continuous_untwist τ
  have hK : ∀ θ, HasDerivAt (fun θ => untwist τ θ * G s θ)
      (-((τ : ℂ) * Complex.I) * (untwist τ θ * G s θ) + untwist τ θ * Gθ s θ) θ := fun θ => by
    convert (hasDerivAt_untwist τ θ).mul (hG.deriv_θ s hs θ) using 1; ring
  have hK'c : Continuous fun θ =>
      -((τ : ℂ) * Complex.I) * (untwist τ θ * G s θ) + untwist τ θ * Gθ s θ :=
    (continuous_const.mul (hu.mul hGc)).add (hu.mul hGθc)
  have hper : untwist τ (-π) * G s (-π) = untwist τ π * G s π := by
    rw [hG.twist s hs, ← mul_assoc, untwist_pi_mul_twistPhase]
  have hparts := fourierCoeffOn_deriv_periodic hK hK'c hper n
  have c1 : Continuous fun θ => -((τ : ℂ) * Complex.I) * (untwist τ θ * G s θ) :=
    continuous_const.mul (hu.mul hGc)
  have c2 : Continuous fun θ => untwist τ θ * Gθ s θ := hu.mul hGθc
  rw [fourierCoeffOn_add' c1 c2,
    fourierCoeffOn_const_mul' (fun θ => untwist τ θ * G s θ)] at hparts
  unfold cylMode; linear_combination hparts

/-- **The boundary traces of a `CylinderC1` section are automatically in `ℓ²`** (`H^{1/2}` is
controlled by `L²` of `G` and `G_θ` on the circle, Parseval). Hence `cylSub τ L` is exactly the
set of admissible (`CylAdm`) triples (`mem_cylSub_iff`). -/
theorem memℓp_traceSeq {τ a b : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 τ a b G Gs Gθ)
    {s : ℝ} (hs : s ∈ Ioo a b) : Memℓp (traceSeq τ G s) 2 := by
  have hGc := continuous_slice hG.cont hs
  have hGθc := continuous_slice hG.cont_θ hs
  have hu := continuous_untwist τ
  have h1 := hasSum_sq_fourierCoeffOn' (k := fun θ => untwist τ θ * G s θ) (hu.mul hGc)
  have h2 := hasSum_sq_fourierCoeffOn' (k := fun θ => untwist τ θ * Gθ s θ) (hu.mul hGθc)
  refine memℓp_gen ?_
  have e2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp only [e2, Real.rpow_natCast]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (h1.summable.add h2.summable)
  change ‖traceSeq τ G s n‖ ^ 2 ≤ ‖cylMode τ G n s‖ ^ 2 + ‖cylMode τ Gθ n s‖ ^ 2
  rw [cylMode_θ hG hs n, traceSeq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (traceWeight_pos _).le]
  have hν : ‖(n : ℂ) * Complex.I + (τ : ℂ) * Complex.I‖ = |(n : ℝ) + τ| := by
    rw [← add_mul, norm_mul, Complex.norm_I, mul_one]
    rw [show (n : ℂ) + (τ : ℂ) = (((n : ℝ) + τ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hν, sq_abs]
  have hw : traceWeight (n + τ) ≤ 1 + ((n : ℝ) + τ) ^ 2 := by
    unfold traceWeight
    refine max_le (by nlinarith [sq_nonneg ((n : ℝ) + τ)]) ?_
    nlinarith [abs_nonneg ((n : ℝ) + τ), sq_abs ((n : ℝ) + τ)]
  have := sq_nonneg ‖cylMode τ G n s‖
  nlinarith

/-- **The admissible annulus sections**: `CylAdm` and `ℓ²` boundary traces. -/
def cylSub (τ L : ℝ) : Submodule ℝ CylTriple where
  carrier := {p | CylAdm τ L p ∧ Memℓp (traceSeq τ p.1 0) 2 ∧ Memℓp (traceSeq τ p.1 L) 2}
  add_mem' := by
    rintro p p' ⟨hp, h0, hL⟩ ⟨hp', h0', hL'⟩
    obtain ⟨a, b, h1, h2, h3, h4, hG, hG'⟩ := hp.common hp'
    refine ⟨⟨a, b, h1, h2, h3, h4, hG.add hG'⟩, ?_, ?_⟩
    · rw [Prod.fst_add, traceSeq_add hG hG' ⟨h1, h3⟩]; exact h0.add h0'
    · rw [Prod.fst_add, traceSeq_add hG hG' ⟨h2, h4⟩]; exact hL.add hL'
  zero_mem' := by
    refine ⟨⟨-|L| - 1, |L| + 1, by linarith [abs_nonneg L], by linarith [neg_abs_le L], by positivity,
      by linarith [le_abs_self L], cylinderC1_zero τ _ _⟩, ?_, ?_⟩ <;>
    · rw [Prod.fst_zero, traceSeq_zero]; exact zero_memℓp
  smul_mem' := by
    rintro c p ⟨⟨a, b, h1, h2, h3, h4, hG⟩, h0, hL⟩
    refine ⟨⟨a, b, h1, h2, h3, h4, hG.smul c⟩, ?_, ?_⟩
    · rw [Prod.smul_fst, traceSeq_smul]; exact h0.const_smul _
    · rw [Prod.smul_fst, traceSeq_smul]; exact hL.const_smul _

theorem mem_cylSub_iff {τ L : ℝ} {p : CylTriple} : p ∈ cylSub τ L ↔ CylAdm τ L p := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · obtain ⟨a, b, h1, -, h3, -, hG⟩ := h; exact memℓp_traceSeq hG ⟨h1, h3⟩
  · obtain ⟨a, b, -, h2, -, h4, hG⟩ := h; exact memℓp_traceSeq hG ⟨h2, h4⟩

section CylSub

variable {τ L : ℝ}

theorem cylSub_adm (p : cylSub τ L) : CylAdm τ L p.1 := p.2.1

/-- `G_s + i G_θ`. -/
def dbarField (p : CylTriple) : ℝ → ℝ → ℂ := fun s θ => p.2.1 s θ + Complex.I * p.2.2 s θ

theorem dbarField_add (p p' : CylTriple) : dbarField (p + p') = dbarField p + dbarField p' := by
  funext s θ; simp only [dbarField, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem dbarField_smul (c : ℝ) (p : CylTriple) : dbarField (c • p) = c • dbarField p := by
  funext s θ
  simp only [dbarField, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul]; ring

theorem continuousOn_dbarField {a b : ℝ} {p : CylTriple} (hG : CylinderC1 τ a b p.1 p.2.1 p.2.2) :
    ContinuousOn (Function.uncurry (dbarField p)) (Ioo a b ×ˢ univ) :=
  hG.cont_s.add (continuousOn_const.mul hG.cont_θ)

theorem CylAdm.common₃ {p p' p'' : CylTriple} (hp : CylAdm τ L p) (hp' : CylAdm τ L p')
    (hp'' : CylAdm τ L p'') :
    ∃ a b : ℝ, a < 0 ∧ L < b ∧ CylinderC1 τ a b p.1 p.2.1 p.2.2 ∧
      CylinderC1 τ a b p'.1 p'.2.1 p'.2.2 ∧ CylinderC1 τ a b p''.1 p''.2.1 p''.2.2 := by
  obtain ⟨a, b, h1, -, -, h4, hG⟩ := hp
  obtain ⟨a', b', h1', -, -, h4', hG'⟩ := hp'
  obtain ⟨a'', b'', h1'', -, -, h4'', hG''⟩ := hp''
  refine ⟨max a (max a' a''), min b (min b' b''), max_lt h1 (max_lt h1' h1''),
    lt_min h4 (lt_min h4' h4''), hG.mono (le_max_left _ _) (min_le_left _ _),
    hG'.mono (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _)),
    hG''.mono (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))⟩

/-- A linear field `F` of the triple (e.g. `G`, or `G_s + i G_θ`), continuous on the strip. -/
structure LinField (τ L : ℝ) where
  F : CylTriple → ℝ → ℝ → ℂ
  add : ∀ p p', F (p + p') = F p + F p'
  smul : ∀ (c : ℝ) p, F (c • p) = c • F p
  cont : ∀ (p : CylTriple) (a b : ℝ), CylinderC1 τ a b p.1 p.2.1 p.2.2 →
    ContinuousOn (Function.uncurry (F p)) (Ioo a b ×ˢ univ)

theorem LinField.rectPair_add (Φ : LinField τ L) (p p' p'' : cylSub τ L) :
    rectPair L (Φ.F (p + p').1) (Φ.F p''.1) =
      rectPair L (Φ.F p.1) (Φ.F p''.1) + rectPair L (Φ.F p'.1) (Φ.F p''.1) := by
  obtain ⟨a, b, ha, hb, hG, hG', hG''⟩ :=
    CylAdm.common₃ (cylSub_adm p) (cylSub_adm p') (cylSub_adm p'')
  rw [Submodule.coe_add, Φ.add]
  exact rectPair_add_left ha hb (Φ.cont _ a b hG) (Φ.cont _ a b hG') (Φ.cont _ a b hG'')

/-- The nonnegative symmetric bilinear form `(p, p') ↦ c · rectPair L (F p) (F p')`, `c ≥ 0`. -/
def LinField.posForm (Φ : LinField τ L) (c : ℝ) (hc : 0 ≤ c) : PosForm (cylSub τ L) where
  b := LinearMap.mk₂ ℝ (fun p p' => c * rectPair L (Φ.F p.1) (Φ.F p'.1))
    (fun p p' p'' => by dsimp only; rw [Φ.rectPair_add]; ring)
    (fun r p p' => by
      change c * rectPair L (Φ.F (r • p.1)) (Φ.F p'.1) = r • (c * rectPair L (Φ.F p.1) (Φ.F p'.1))
      rw [Φ.smul, rectPair_smul_left, smul_eq_mul]; ring)
    (fun p p' p'' => by
      dsimp only
      rw [rectPair_comm, Φ.rectPair_add, rectPair_comm L (Φ.F p'.1), rectPair_comm L (Φ.F p''.1)]
      ring)
    (fun r p p' => by
      change c * rectPair L (Φ.F p.1) (Φ.F (r • p'.1)) = r • (c * rectPair L (Φ.F p.1) (Φ.F p'.1))
      rw [rectPair_comm, Φ.smul, rectPair_smul_left, smul_eq_mul, rectPair_comm]; ring)
  symm p p' := by
    change c * rectPair L (Φ.F p.1) (Φ.F p'.1) = c * rectPair L (Φ.F p'.1) (Φ.F p.1)
    rw [rectPair_comm]
  nonneg p := mul_nonneg hc (rectPair_self_nonneg L _)

theorem LinField.posForm_apply (Φ : LinField τ L) (c : ℝ) (hc : 0 ≤ c) (p p' : cylSub τ L) :
    (Φ.posForm c hc).b p p' = c * rectPair L (Φ.F p.1) (Φ.F p'.1) := rfl

/-- The field `G`. -/
def valField (τ L : ℝ) : LinField τ L where
  F p := p.1
  add _ _ := rfl
  smul _ _ := rfl
  cont _ _ _ hG := hG.cont

/-- The field `G_s + i G_θ`. -/
def dbarLinField (τ L : ℝ) : LinField τ L where
  F := dbarField
  add := dbarField_add
  smul := dbarField_smul
  cont _ _ _ hG := continuousOn_dbarField hG

/-- **The ∂̄-energy form** `¼ ∫∫ ⟪G_s + iG_θ, H_s + iH_θ⟫`. -/
def qPos (τ L : ℝ) : PosForm (cylSub τ L) := (dbarLinField τ L).posForm (1 / 4) (by norm_num)

/-- **The mass form** `∫∫ ⟪G, H⟫`. -/
def mPos (τ L : ℝ) : PosForm (cylSub τ L) := (valField τ L).posForm 1 zero_le_one

end CylSub

/-! ### The boundary trace -/

section Trace

variable {τ L : ℝ}

/-- The trace coordinates of `p` at `s = 0` as an element of `ℓ²`. -/
def trace0 (p : cylSub τ L) : L2Z := ⟨traceSeq τ p.1.1 0, p.2.2.1⟩

/-- The trace coordinates of `p` at `s = L` as an element of `ℓ²`. -/
def traceL (p : cylSub τ L) : L2Z := ⟨traceSeq τ p.1.1 L, p.2.2.2⟩

theorem trace0_add (p p' : cylSub τ L) : trace0 (p + p') = trace0 p + trace0 p' := by
  obtain ⟨a, b, h1, -, h3, -, hG, hG'⟩ := (cylSub_adm p).common (cylSub_adm p')
  refine lp.ext ?_
  change traceSeq τ (p.1.1 + p'.1.1) 0 = traceSeq τ p.1.1 0 + traceSeq τ p'.1.1 0
  exact traceSeq_add hG hG' ⟨h1, h3⟩

theorem traceL_add (p p' : cylSub τ L) : traceL (p + p') = traceL p + traceL p' := by
  obtain ⟨a, b, -, h2, -, h4, hG, hG'⟩ := (cylSub_adm p).common (cylSub_adm p')
  refine lp.ext ?_
  change traceSeq τ (p.1.1 + p'.1.1) L = traceSeq τ p.1.1 L + traceSeq τ p'.1.1 L
  exact traceSeq_add hG hG' ⟨h2, h4⟩

theorem trace0_smul (c : ℝ) (p : cylSub τ L) : trace0 (c • p) = (c : ℂ) • trace0 p := by
  refine lp.ext ?_
  change traceSeq τ (c • p.1.1) 0 = (c : ℂ) • traceSeq τ p.1.1 0
  exact traceSeq_smul τ c _ 0

theorem traceL_smul (c : ℝ) (p : cylSub τ L) : traceL (c • p) = (c : ℂ) • traceL p := by
  refine lp.ext ?_
  change traceSeq τ (c • p.1.1) L = (c : ℂ) • traceSeq τ p.1.1 L
  exact traceSeq_smul τ c _ L

/-- **The two boundary traces** `γ G = (√w gₙ(0), √w gₙ(L))`. -/
def γD (τ L : ℝ) : cylSub τ L →ₗ[ℝ] TwoCircleTraceSpace where
  toFun p := WithLp.toLp 2 (Realify.up (trace0 p), Realify.up (traceL p))
  map_add' p p' := by
    rw [trace0_add, traceL_add]; rfl
  map_smul' c p := by
    rw [trace0_smul, traceL_smul]; rfl

theorem γD_fst (p : cylSub τ L) : Realify.down (γD τ L p).fst = trace0 p := rfl

theorem γD_snd (p : cylSub τ L) : Realify.down (γD τ L p).snd = traceL p := rfl

theorem sqrt_traceWeight_ne (τ : ℝ) (n : ℤ) : (Real.sqrt (traceWeight (n + τ)) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (traceWeight_pos _)).ne'

theorem modeValue_traceSeq (G : ℝ → ℝ → ℂ) (s : ℝ) (hm : Memℓp (traceSeq τ G s) 2) (n : ℤ) :
    modeValue τ (⟨traceSeq τ G s, hm⟩ : L2Z) n = cylMode τ G n s := by
  change traceSeq τ G s n / _ = _
  rw [traceSeq, mul_div_cancel_left₀ _ (sqrt_traceWeight_ne τ n)]

theorem modeValue_γD_fst (p : cylSub τ L) (n : ℤ) :
    modeValue τ (Realify.down (γD τ L p).fst) n = cylMode τ p.1.1 n 0 :=
  modeValue_traceSeq _ _ _ n

theorem modeValue_γD_snd (p : cylSub τ L) (n : ℤ) :
    modeValue τ (Realify.down (γD τ L p).snd) n = cylMode τ p.1.1 n L :=
  modeValue_traceSeq _ _ _ n

/-- If the modes of `G` at `s` are the mode values of `f`, the trace sequence is `f`. -/
theorem traceSeq_eq_of_modeValue {G : ℝ → ℝ → ℂ} {s : ℝ} {f : L2Z}
    (h : ∀ n, cylMode τ G n s = modeValue τ f n) : traceSeq τ G s = ⇑f := by
  funext n
  rw [traceSeq, h n, modeValue, mul_div_cancel₀ _ (sqrt_traceWeight_ne τ n)]

end Trace

/-! ### The energy space `Va`: closure of the graph -/

section Space

variable (τ L : ℝ)

/-- The ambient Hilbert space `K = Ĥ_q ⊕ Ĥ_m ⊕ TwoCircleTraceSpace`. -/
def KSpace : Type :=
  WithLp 2 ((qPos τ L).Hilb × WithLp 2 ((mPos τ L).Hilb × TwoCircleTraceSpace))

/-- The inner factor `Ĥ_m ⊕ TwoCircleTraceSpace`. -/
abbrev KInner : Type := WithLp 2 ((mPos τ L).Hilb × TwoCircleTraceSpace)

instance instNACGK : NormedAddCommGroup (KSpace τ L) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 ((qPos τ L).Hilb × KInner τ L)))
instance instIPSK : InnerProductSpace ℝ (KSpace τ L) :=
  inferInstanceAs (InnerProductSpace ℝ (WithLp 2 ((qPos τ L).Hilb × KInner τ L)))
instance instCSK : CompleteSpace (KSpace τ L) :=
  inferInstanceAs (CompleteSpace (WithLp 2 ((qPos τ L).Hilb × KInner τ L)))

/-- Into `K`. -/
def toK (x : (qPos τ L).Hilb) (y : (mPos τ L).Hilb) (φ : TwoCircleTraceSpace) : KSpace τ L :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (y, φ))

/-- The graph map `G ↦ (G, G, γ G)`. -/
def Φ : cylSub τ L →ₗ[ℝ] KSpace τ L where
  toFun p := toK τ L ((qPos τ L).emb p) ((mPos τ L).emb p) (γD τ L p)
  map_add' p p' := by simp only [map_add]; rfl
  map_smul' c p := by simp only [map_smul]; rfl

/-- The `q`-component of `K`. -/
def πq : KSpace τ L →L[ℝ] (qPos τ L).Hilb := WithLp.fstL 2 ℝ (qPos τ L).Hilb (KInner τ L)

/-- The `m`-component of `K`. -/
def πm : KSpace τ L →L[ℝ] (mPos τ L).Hilb :=
  (WithLp.fstL 2 ℝ (mPos τ L).Hilb TwoCircleTraceSpace).comp
    (WithLp.sndL 2 ℝ (qPos τ L).Hilb (KInner τ L))

/-- The trace component of `K`. -/
def πγ : KSpace τ L →L[ℝ] TwoCircleTraceSpace :=
  (WithLp.sndL 2 ℝ (mPos τ L).Hilb TwoCircleTraceSpace).comp
    (WithLp.sndL 2 ℝ (qPos τ L).Hilb (KInner τ L))

theorem πq_Φ (p : cylSub τ L) : πq τ L (Φ τ L p) = (qPos τ L).emb p := rfl
theorem πm_Φ (p : cylSub τ L) : πm τ L (Φ τ L p) = (mPos τ L).emb p := rfl
theorem πγ_Φ (p : cylSub τ L) : πγ τ L (Φ τ L p) = γD τ L p := rfl

theorem norm_sq_K (k : KSpace τ L) :
    ‖k‖ ^ 2 = ‖πq τ L k‖ ^ 2 + ‖πm τ L k‖ ^ 2 + ‖πγ τ L k‖ ^ 2 := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (α := (qPos τ L).Hilb) (β := KInner τ L) k
  have h2 := WithLp.prod_norm_sq_eq_of_L2 (α := (mPos τ L).Hilb) (β := TwoCircleTraceSpace)
    (WithLp.snd k)
  change ‖k‖ ^ 2 = ‖WithLp.fst k‖ ^ 2 + ‖WithLp.fst (WithLp.snd k)‖ ^ 2 +
    ‖WithLp.snd (WithLp.snd k)‖ ^ 2
  rw [h1, h2]; ring

/-- **The annulus energy space** `Va τ L ⊆ K`: the closure of the graph of the admissible
sections. -/
def VaSub : Submodule ℝ (KSpace τ L) := (LinearMap.range (Φ τ L)).topologicalClosure

/-- The annulus energy space as a type. -/
abbrev Va : Type := VaSub τ L

instance instNACGVa : NormedAddCommGroup (Va τ L) := Submodule.normedAddCommGroup _
instance instIPSVa : InnerProductSpace ℝ (Va τ L) := Submodule.innerProductSpace _
instance instNSVa : NormedSpace ℝ (Va τ L) := InnerProductSpace.toNormedSpace
instance instCSVa : CompleteSpace (Va τ L) := Submodule.topologicalClosure.completeSpace _

/-- An admissible section as an element of `Va`. -/
def ΦVa : cylSub τ L →ₗ[ℝ] Va τ L :=
  (Φ τ L).codRestrict (VaSub τ L) fun p =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ p)

@[simp] theorem coe_ΦVa (p : cylSub τ L) : ((ΦVa τ L p : Va τ L) : KSpace τ L) = Φ τ L p := rfl

/-- **Closure induction**: a closed property of `K` holding on the graph holds on `Va`. -/
theorem Va_induction {P : KSpace τ L → Prop} (hP : IsClosed {k | P k})
    (h : ∀ p, P (Φ τ L p)) (x : Va τ L) : P x := by
  have hx : (x : KSpace τ L) ∈ closure (Set.range (Φ τ L)) := by
    have h2 : (x : KSpace τ L) ∈ ((LinearMap.range (Φ τ L)).topologicalClosure : Set _) := x.2
    rwa [Submodule.topologicalClosure_coe, LinearMap.coe_range] at h2
  exact closure_minimal (by rintro _ ⟨p, rfl⟩; exact h p) hP hx

/-- The inclusion `Va → K`. -/
def ιVa : Va τ L →L[ℝ] KSpace τ L := (VaSub τ L).subtypeL

/-- **The ∂̄-energy form on `Va`.** -/
def qVa : Va τ L →L[ℝ] Va τ L →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((πq τ L).comp (ιVa τ L)) ((πq τ L).comp (ιVa τ L))

/-- **The `L²` mass form on `Va`.** -/
def mVa : Va τ L →L[ℝ] Va τ L →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((πm τ L).comp (ιVa τ L)) ((πm τ L).comp (ιVa τ L))

/-- **The trace on `Va`.** -/
def γVa : Va τ L →L[ℝ] TwoCircleTraceSpace := (πγ τ L).comp (ιVa τ L)

theorem qVa_apply (u v : Va τ L) : qVa τ L u v = ⟪πq τ L u, πq τ L v⟫_ℝ := rfl
theorem mVa_apply (u v : Va τ L) : mVa τ L u v = ⟪πm τ L u, πm τ L v⟫_ℝ := rfl
theorem γVa_apply (u : Va τ L) : γVa τ L u = πγ τ L u := rfl

theorem γVa_ΦVa (p : cylSub τ L) : γVa τ L (ΦVa τ L p) = γD τ L p := rfl

theorem qVa_ΦVa (p p' : cylSub τ L) :
    qVa τ L (ΦVa τ L p) (ΦVa τ L p') = 1 / 4 * rectPair L (dbarField p.1) (dbarField p'.1) :=
  (qPos τ L).inner_emb p p'

theorem mVa_ΦVa (p p' : cylSub τ L) :
    mVa τ L (ΦVa τ L p) (ΦVa τ L p') = 1 * rectPair L p.1.1 p'.1.1 :=
  (mPos τ L).inner_emb p p'

/-- **The norm of `Va` is the form norm** `q + m + ‖γ ·‖²`. -/
theorem norm_sq_Va (u : Va τ L) :
    ‖u‖ ^ 2 = qVa τ L u u + mVa τ L u u + ‖γVa τ L u‖ ^ 2 := by
  rw [qVa_apply, mVa_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, γVa_apply,
    ← norm_sq_K]
  rfl

end Space

/-! ### Energies of admissible sections -/

section Energy

variable {τ L : ℝ}

/-- `cylEnergy = ¼ ∫∫ |G_s + iG_θ|² + μ ∫∫ |G|²` as `rectPair`s. -/
theorem cylEnergy_eq_rectPair {a b μ : ℝ} (ha : a < 0) (hb : L < b) (hL : 0 ≤ L)
    {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 τ a b G Gs Gθ) :
    cylEnergy μ L G Gs Gθ =
      1 / 4 * rectPair L (fun s θ => Gs s θ + Complex.I * Gθ s θ)
        (fun s θ => Gs s θ + Complex.I * Gθ s θ) + μ * (1 * rectPair L G G) := by
  have hX : ContinuousOn (Function.uncurry fun s θ => Gs s θ + Complex.I * Gθ s θ)
      (Ioo a b ×ˢ univ) := hG.cont_s.add (continuousOn_const.mul hG.cont_θ)
  have hX2 : ContinuousOn (Function.uncurry fun s θ => ‖Gs s θ + Complex.I * Gθ s θ‖ ^ 2)
      (Ioo a b ×ˢ univ) := hX.norm.pow 2
  have hG2 : ContinuousOn (Function.uncurry fun s θ => ‖G s θ‖ ^ 2) (Ioo a b ×ˢ univ) :=
    hG.cont.norm.pow 2
  have hsub := Icc_subset_Ioo_strip ha hb
  rw [cylEnergy, intervalIntegral.integral_of_le hL, rectPair_self, rectPair_self, one_mul]
  have h : EqOn (fun s => ∫ θ in -π..π,
      (1 / 4 * ‖Gs s θ + Complex.I * Gθ s θ‖ ^ 2 + μ * ‖G s θ‖ ^ 2))
      (fun s => 1 / 4 * (∫ θ in -π..π, ‖Gs s θ + Complex.I * Gθ s θ‖ ^ 2) +
        μ * ∫ θ in -π..π, ‖G s θ‖ ^ 2) (Ioc 0 L) := by
    intro s hs
    have hs' := hsub (Ioc_subset_Icc_self hs)
    simp only
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · exact (continuous_const.mul (continuous_slice hX2 hs')).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_slice hG2 hs')).intervalIntegrable _ _
  rw [setIntegral_congr_fun measurableSet_Ioc h, integral_add
    ((integrableOn_rect ha hb hX2).const_mul _) ((integrableOn_rect ha hb hG2).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- **On the graph, `q_μ = cylEnergy μ L`** (`0 ≤ L`). -/
theorem qt_ΦVa (hL : 0 ≤ L) (μ : ℝ) (p : cylSub τ L) :
    qVa τ L (ΦVa τ L p) (ΦVa τ L p) + μ * mVa τ L (ΦVa τ L p) (ΦVa τ L p) =
      cylEnergy μ L p.1.1 p.1.2.1 p.1.2.2 := by
  obtain ⟨a, b, ha, -, -, hb, hG⟩ := cylSub_adm p
  rw [qVa_ΦVa, mVa_ΦVa, cylEnergy_eq_rectPair ha hb hL hG]
  rfl

/-- **Lower bound on the graph**: `2π · annulusModeQuad (γ G) ≤ cylEnergy μ L G`. -/
theorem two_pi_annulusModeQuad_le_ΦVa (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ) (p : cylSub τ L) :
    2 * π * annulusModeQuad τ μ L (γD τ L p) ≤
      qVa τ L (ΦVa τ L p) (ΦVa τ L p) + μ * mVa τ L (ΦVa τ L p) (ΦVa τ L p) := by
  rw [qt_ΦVa hL.le]
  obtain ⟨a, b, ha, -, -, hb, hG⟩ := cylSub_adm p
  have h := annulusModeQuad_le_cylEnergy hG hL ha hb hμ (γD τ L p) (modeValue_γD_fst p)
    (modeValue_γD_snd p)
  have hπ : 0 < 2 * π := by positivity
  calc 2 * π * annulusModeQuad τ μ L (γD τ L p)
      ≤ 2 * π * ((2 * π)⁻¹ * cylEnergy μ L p.1.1 p.1.2.1 p.1.2.2) :=
        mul_le_mul_of_nonneg_left h hπ.le
    _ = _ := by field_simp

/-- **Attainment for Fourier truncations**: the explicit minimizer is an admissible section with
trace `twoTrunc s φ` and energy `2π · annulusModeQuad`. -/
theorem exists_cylSub_twoTrunc (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ) (s : Finset ℤ)
    (φ : TwoCircleTraceSpace) :
    ∃ p : cylSub τ L, γD τ L p = twoTrunc s φ ∧
      qVa τ L (ΦVa τ L p) (ΦVa τ L p) + μ * mVa τ L (ΦVa τ L p) (ΦVa τ L p) =
        2 * π * annulusModeQuad τ μ L (twoTrunc s φ) := by
  set ψ := twoTrunc s φ
  obtain ⟨a, b, G, Gs, Gθ, ha, hb, hG, h0, h1, hE⟩ :=
    (annulusModeQuad_twoTrunc_isLeast (τ := τ) hL hμ s φ).1
  have e0 := traceSeq_eq_of_modeValue h0
  have eL := traceSeq_eq_of_modeValue h1
  have m0 : Memℓp (traceSeq τ G 0) 2 := by rw [e0]; exact (Realify.down ψ.fst).2
  have mL : Memℓp (traceSeq τ G L) 2 := by rw [eL]; exact (Realify.down ψ.snd).2
  let p : cylSub τ L := ⟨(G, Gs, Gθ), ⟨⟨a, b, ha, by linarith, by linarith, hb, hG⟩, m0, mL⟩⟩
  refine ⟨p, ?_, ?_⟩
  · have t0 : trace0 p = Realify.down ψ.fst := lp.ext e0
    have tL : traceL p = Realify.down ψ.snd := lp.ext eL
    change WithLp.toLp 2 (Realify.up (trace0 p), Realify.up (traceL p)) = ψ
    rw [t0, tL]; rfl
  · rw [qt_ΦVa hL.le]
    change cylEnergy μ L G Gs Gθ = _
    have hπ : (2 * π) ≠ 0 := by positivity
    rw [hE]; field_simp

end Energy

/-! ### The annulus `KerClosedForm` -/

section AnnulusForm

variable (τ : ℝ) {L : ℝ}

/-- **`γ : Va → TwoCircleTraceSpace` is surjective** (`0 < L`). -/
theorem γVa_surjective (hL : 0 < L) : Function.Surjective (γVa τ L) := by
  set C := annulusOpBound 1 L
  set D := 4 * π * |C| + 1 with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg C; have := Real.pi_pos; nlinarith
  refine surjective_of_approx (γVa τ L) (3 / 2 * D) fun y => ?_
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy], by simp [hy]⟩
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨s, hs⟩ := ((tendsto_twoTrunc y).eventually
    (Metric.ball_mem_nhds y (half_pos hy0))).exists
  rw [dist_eq_norm] at hs
  obtain ⟨p, hγ, hE⟩ := exists_cylSub_twoTrunc (τ := τ) hL one_pos s y
  set ψ := twoTrunc s y
  refine ⟨ΦVa τ L p, ?_, ?_⟩
  · rw [γVa_ΦVa, hγ]; exact hs.le
  · have hψ : ‖ψ‖ ≤ 3 / 2 * ‖y‖ := by
      have := norm_le_insert' ψ y
      have h2 : ‖ψ‖ ≤ ‖y‖ + ‖ψ - y‖ := by
        calc ‖ψ‖ = ‖y + (ψ - y)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
    have hQ := abs_annulusModeQuad_le τ one_pos hL ψ
    have hn := norm_sq_Va τ L (ΦVa τ L p)
    rw [γVa_ΦVa, hγ] at hn
    rw [one_mul] at hE
    have hx2 : ‖ΦVa τ L p‖ ^ 2 ≤ D * ‖ψ‖ ^ 2 := by
      rw [hn, hE, hD]
      have h1 : 2 * π * annulusModeQuad τ 1 L ψ ≤ 2 * π * (2 * |C| * ‖ψ‖ ^ 2) := by
        have : annulusModeQuad τ 1 L ψ ≤ 2 * |C| * ‖ψ‖ ^ 2 := by
          have := le_abs_self (annulusModeQuad τ 1 L ψ)
          have := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ‖ψ‖)
          nlinarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    have hx2' : ‖ΦVa τ L p‖ ^ 2 ≤ (3 / 2 * D * ‖y‖) ^ 2 := by
      have hψ2 : ‖ψ‖ ^ 2 ≤ (3 / 2 * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hψ 2
      calc ‖ΦVa τ L p‖ ^ 2 ≤ D * ‖ψ‖ ^ 2 := hx2
        _ ≤ D * (3 / 2 * ‖y‖) ^ 2 := mul_le_mul_of_nonneg_left hψ2 (by linarith)
        _ ≤ D * D * (3 / 2 * ‖y‖) ^ 2 := by
          have := sq_nonneg (3 / 2 * ‖y‖)
          have : D * 1 ≤ D * D := mul_le_mul_of_nonneg_left hD1 (by linarith)
          nlinarith
        _ = _ := by ring
    calc ‖ΦVa τ L p‖ ≤ 3 / 2 * D * ‖y‖ :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hx2'
      _ = _ := by ring

/-- **The collar annulus piece as a `KerClosedForm`**: form domain `Va τ L` (closure of the graph
of admissible sections), `q` the ∂̄-energy, `m` the `L²` mass, `γ` the two boundary traces. The
form norm is `q + m` on `ker γ`, so it is closed on `ker γ`; it is **not** closed on `Va`
(`annulus_not_isCoercive`). -/
def annulusKerClosedForm (hL : 0 < L) : KerClosedForm (Va τ L) TwoCircleTraceSpace where
  q := qVa τ L
  q_symm u v := by rw [qVa_apply, qVa_apply, real_inner_comm]
  m := mVa τ L
  m_symm u v := by rw [mVa_apply, mVa_apply, real_inner_comm]
  m_nonneg u := by rw [mVa_apply]; exact real_inner_self_nonneg
  γ := γVa τ L
  surj := γVa_surjective τ hL
  q_nonneg₀ u _ := by rw [qVa_apply]; exact real_inner_self_nonneg
  closed₀ := ⟨1, one_pos, fun u hu => by
    rw [one_mul, norm_sq_Va, hu, norm_zero]; simp⟩

@[simp] theorem annulusKerClosedForm_γ (hL : 0 < L) :
    (annulusKerClosedForm τ hL).γ = γVa τ L := rfl

theorem annulusKerClosedForm_qt_apply (hL : 0 < L) (μ : ℝ) (u v : Va τ L) :
    (annulusKerClosedForm τ hL).qt μ u v = qVa τ L u v + μ * mVa τ L u v :=
  (annulusKerClosedForm τ hL).qt_apply μ u v

/-- **Lower bound on all of `Va`**: `2π · annulusModeQuad (γ u) ≤ q_μ(u, u)`, by closure
from the graph. -/
theorem two_pi_annulusModeQuad_le (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ) (u : Va τ L) :
    2 * π * annulusModeQuad τ μ L (γVa τ L u) ≤ (annulusKerClosedForm τ hL).qt μ u u := by
  rw [annulusKerClosedForm_qt_apply]
  refine Va_induction τ L (P := fun k => 2 * π * annulusModeQuad τ μ L (πγ τ L k) ≤
    ⟪πq τ L k, πq τ L k⟫_ℝ + μ * ⟪πm τ L k, πm τ L k⟫_ℝ) ?_ (fun p => ?_) u
  · refine isClosed_le ?_ ?_
    · exact continuous_const.mul ((continuous_annulusModeQuad τ hμ hL).comp (πγ τ L).continuous)
    · exact ((πq τ L).continuous.inner (πq τ L).continuous).add
        (continuous_const.mul ((πm τ L).continuous.inner (πm τ L).continuous))
  · exact two_pi_annulusModeQuad_le_ΦVa hL hμ p

/-- **The annulus DtN operator is `2π • annulusDtNOp`**: for every `μ > 0`,
`(annulusKerClosedForm τ hL).R μ = (2 * π) • annulusDtNOp τ μ L`. -/
theorem annulusKerClosedForm_R (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ) :
    (annulusKerClosedForm τ hL).R μ = (2 * π) • annulusDtNOp τ μ L := by
  set Fa := annulusKerClosedForm τ hL
  rw [Fa.R_of_pos hμ]
  have hN : ∀ φ ψ, ⟪((2 * π) • annulusDtNOp τ μ L) φ, ψ⟫_ℝ =
      ⟪((2 * π) • annulusDtNOp τ μ L) ψ, φ⟫_ℝ := fun φ ψ => by
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]
    rw [inner_annulusDtNOp_left, real_inner_comm]
  have hQ : ∀ φ, ⟪((2 * π) • annulusDtNOp τ μ L) φ, φ⟫_ℝ = 2 * π * annulusModeQuad τ μ L φ :=
    fun φ => by
      rw [ContinuousLinearMap.smul_apply, real_inner_smul_left, inner_annulusDtNOp_self τ hμ hL]
  refine (Fa.toKerFormData μ hμ).dtn_eq_of_dense_dirichlet hN (fun w => ?_)
    (D := Set.range fun sφ : Finset ℤ × TwoCircleTraceSpace => twoTrunc sφ.1 sφ.2) ?_ ?_
  · rw [hQ]; exact two_pi_annulusModeQuad_le τ hL hμ w
  · intro φ
    exact mem_closure_of_tendsto (tendsto_twoTrunc φ)
      (Eventually.of_forall fun s => ⟨(s, φ), rfl⟩)
  · rintro _ ⟨⟨s, φ⟩, rfl⟩
    obtain ⟨p, hγ, hE⟩ := exists_cylSub_twoTrunc (τ := τ) hL hμ s φ
    refine ⟨ΦVa τ L p, hγ, ?_⟩
    change (annulusKerClosedForm τ hL).qt μ (ΦVa τ L p) (ΦVa τ L p) ≤ _
    rw [annulusKerClosedForm_qt_apply, hE, hQ]

/-- `⟪R(μ) φ, φ⟫ = 2π · annulusModeQuad τ μ L φ`. -/
theorem inner_annulusKerClosedForm_R (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ) (φ : TwoCircleTraceSpace) :
    ⟪(annulusKerClosedForm τ hL).R μ φ, φ⟫_ℝ = 2 * π * annulusModeQuad τ μ L φ := by
  rw [annulusKerClosedForm_R τ hL hμ, ContinuousLinearMap.smul_apply, real_inner_smul_left,
    inner_annulusDtNOp_self τ hμ hL]

/-- **Consistency with the obstruction**: the annulus form `q_μ` is **not** coercive on `Va`
(otherwise it would be a `FormData` with DtN `2π • annulusDtNOp`, contradicting
`formData_dtn_ne_smul_annulusDtNOp`). So the annulus piece genuinely needs `KerClosedForm`. -/
theorem annulus_not_isCoercive (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsCoercive ((annulusKerClosedForm τ hL).qt μ) := by
  intro hc
  set Fa := annulusKerClosedForm τ hL
  let S : FormData (Va τ L) TwoCircleTraceSpace TwoCircleTraceSpace :=
    { a := Fa.qt μ
      coercive := hc
      symm := (Fa.toKerFormData μ hμ).symm
      γ := Fa.γ
      surj := Fa.surj
      ι := 0 }
  have h1 : KerFormData.ofFormData S = Fa.toKerFormData μ hμ := rfl
  have h2 : S.dtn = (2 * π) • annulusDtNOp τ μ L := by
    rw [← KerFormData.ofFormData_dtn, h1, ← Fa.R_of_pos hμ, annulusKerClosedForm_R τ hL hμ]
  exact formData_dtn_ne_smul_annulusDtNOp S τ hμ hL (2 * π) h2

end AnnulusForm

/-! ### `R = N_out + 2π • annulusDtNOp` -/

section Splitting

variable {V Vo H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **`R(μ) = N_out(μ) + 2π • annulusDtNOp τ μ L`** for a closed form `F` (the surface) split
along the two-circle cut into an outside `Ker`-piece `Fo` and the annulus piece
`annulusKerClosedForm τ hL`. -/
theorem R_eq_add_two_pi_annulusDtNOp (τ : ℝ) {L : ℝ} (hL : 0 < L)
    {F : ClosedForm V TwoCircleTraceSpace H} {Fo : KerClosedForm Vo TwoCircleTraceSpace}
    (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo (annulusKerClosedForm τ hL))
    {μ : ℝ} (hμ : 0 < μ) :
    F.R μ = Fo.R μ + (2 * π) • annulusDtNOp τ μ L := by
  rw [X.R_eq_of_closedForm hμ, annulusKerClosedForm_R τ hL hμ]

end Splitting

end ArithCoh.Jorgenson.Gluing.CollarDtN
